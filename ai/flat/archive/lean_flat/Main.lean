import UM.Flat.Engine
/-
umflatl: command line of ai/flat/c/umflat.c, so ai/flat/c/crosscheck.py / sample_runs.py can test it (UMFLAT_BIN):
  umflatl series k newmask lmax tmax y0 s1 J lo hi   -> one outcome byte per raw index on stdout (binary)
  umflatl series k newmask lmax tmax y0 s1 B seed n  -> time n random unpruned attempts
-/
open UM.Flat

def main (args : List String) : IO UInt32 := do
  match args with
  | [ser, k, nm, lmax, tmax, y0, s1, mode, a, b] =>
    let c : Cfg := { series := ser.toNat!, k := k.toNat!, newMask := nm.toNat!, lmax := lmax.toNat!,
                     tmax := tmax.toNat!, y0 := y0.toInt!, s1 := s1.toNat! }
    let lo := a.toNat!
    let hi := b.toNat!
    let mut st := St.init
    let mut nsim := 0
    let mut ngt := 0
    let t0 ← IO.monoNanosNow
    if mode == "J" then
      let mut out := ByteArray.emptyWithCapacity (hi - lo)
      for idx in [lo:hi] do
        let d := unrank c.k idx
        if !keepT c d then
          out := out.push 255
        else
          let ((code, gt), s') := (simulate c d).run st |>.run
          st := s'
          out := out.push (UInt8.ofNat code)
          nsim := nsim + 1
          ngt := ngt + gt
      (← IO.getStdout).write out
    else
      let tot := (List.range c.lmax).foldl (fun acc l => acc + c.k ^ (l + 1)) 0
      let mut x : UInt64 := UInt64.ofNat lo + 88172645463325252
      let mut acc := 0
      while nsim < hi do
        x := x ^^^ (x <<< 13)
        x := x ^^^ (x >>> 7)
        x := x ^^^ (x <<< 17)
        let d := unrank c.k (x.toNat % tot)
        if keepT c d then
          let ((code, gt), s') := (simulate c d).run st |>.run
          st := s'
          acc := acc + code
          nsim := nsim + 1
          ngt := ngt + gt
      if acc == 42 then IO.println ""
    let t1 ← IO.monoNanosNow
    let sec := (t1 - t0).toFloat / 1e9
    IO.eprintln s!"umflatl: {nsim} sims, {ngt} gt, {sec} s, {1e6 * sec / (max nsim 1).toFloat} us/sim, {1e6 * sec / (max ngt 1).toFloat} us/gt"
    return 0
  | _ =>
    IO.eprintln "usage: umflatl series k newmask lmax tmax y0 s1 (J lo hi | B seed n)"
    return 2
