/-
  UM.HashOrder : iteration order of `Map<BlockPos,BlockState> deleteAfterMove = Maps.newHashMap()`
  [PistonBaseBlock:268-276, 300-316, 320-332] = java.util.HashMap (ASSUMPTIONS L1, D2).

  Facts about java.util.HashMap used (OpenJDK putVal/resize/treeifyBin/remove/HashIterator):
  * table created at first put with capacity 16, threshold 12; `if (++size > threshold) resize()` (x2).
  * appending to a bin that already holds k >= 8 nodes calls treeifyBin: if capacity < 64 it resizes (x2)
    instead of treeifying; at capacity >= 64 the bin becomes a tree (iteration order changes: DETECTED, D2).
  * resize splits each bin into lo/hi lists preserving relative order; remove keeps the others' order;
    new nodes are appended at the bin tail. Hence, without trees, iteration order =
    sort by (bucket index under the final capacity, insertion time).
  deleteAfterMove only gets <= 12 puts (one per pushed block, all distinct keys) followed by removes.
-/
import UM.Basic

namespace UM

/-- Final capacity after putting the distinct keys `ps` in order; none = a bin would be treeified. -/
def hmCapacity (ps : List Pos) : Option Nat :=
  go ps [] 16 12 0
where
  go : List Pos → List Pos → Nat → Nat → Nat → Option Nat
    | [], _, cap, _, _ => some cap
    | p :: rest, ins, cap, thr, size =>
      let k := (ins.filter (fun q => bucket cap q == bucket cap p)).length
      -- treeifyBin when the bin already had >= 8 nodes (binCount >= TREEIFY_THRESHOLD - 1)
      let cap1 := if k ≥ 8 then (if cap < 64 then some (cap * 2) else none) else some cap
      match cap1 with
      | none => none
      | some c1 =>
        let thr1 := if c1 = cap then thr else thr * (c1 / cap)
        let size' := size + 1
        let (c2, thr2) := if size' > thr1 then (c1 * 2, thr1 * 2) else (c1, thr1)
        go rest (ins ++ [p]) c2 thr2 size'

/-- Insertion sort by a Nat key (stable). -/
def sortByKey {α} (key : α → Nat × Nat) : List α → List α
  | [] => []
  | a :: as => insert a (sortByKey key as)
where
  insert (a : α) : List α → List α
    | [] => [a]
    | b :: bs => if (key a).1 < (key b).1 || ((key a).1 == (key b).1 && (key a).2 ≤ (key b).2)
                 then a :: b :: bs else b :: insert a bs

/-- Iteration order of the entries that survive the removes. `entries` = (key, value) in put order;
    `removed` = keys removed afterwards. none = treeified bin (out of scope). -/
def hmIterOrder {β} (entries : List (Pos × β)) (removed : List Pos) : Option (List (Pos × β)) :=
  match hmCapacity (entries.map (·.1)) with
  | none => none
  | some cap =>
    let indexed := (entries.zip (List.range entries.length)).filter (fun e => !removed.contains e.1.1)
    some ((sortByKey (fun (e : (Pos × β) × Nat) => (bucket cap e.1.1, e.2)) indexed).map (·.1))

end UM
