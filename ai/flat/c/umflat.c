/* umflat.c: UNTRUSTED speed prototype. A line-by-line C transcription of the Lean model
   (ai/lean/UM/{Basic,Block,State,Resolver,HashOrder,Engine,Tick}.lean) plus the pin-hole driver of
   ai/lean/UM/BruteMain.lean (simulate / keep / unrank). Flat state: fixed grid, fixed arrays, no allocation per tick.
   Purpose: measure the speed a flat engine reaches and cross-check outcome bytes against `umbrute`.
   NOT a proof artefact: results only count once a Lean flat engine is proved equal to UM.serverTick.

   Each function keeps the Lean name and the fuel argument `n` (n = 0 -> outOfFuel). Any `setOos` aborts the
   attempt with longjmp: the Lean driver returns code 253 at the next loop check, nothing else is observed.
   Extra code 254 (not in Lean): the prototype's fixed box/arrays overflowed (must never appear in a cross-check).

   usage: umflat series k newmask lmax tmax y0 s1 J lo hi   -> one outcome byte per raw index on stdout (binary)
          umflat series k newmask lmax tmax y0 s1 B seed n  -> time n random unpruned attempts                    */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <setjmp.h>
#include <time.h>

/* ------------------------------------------------------------------ Basic */
enum { D_DOWN, D_UP, D_NORTH, D_SOUTH, D_WEST, D_EAST };

static const int AXIS[6] = {1, 1, 2, 2, 0, 0};                 /* x=0 y=1 z=2 */
static const uint8_t UPDATE_ORDER[6] = {D_WEST, D_EAST, D_DOWN, D_UP, D_NORTH, D_SOUTH};
static const uint8_t SHAPE_ORDER[6] = {D_WEST, D_EAST, D_NORTH, D_SOUTH, D_DOWN, D_UP};
static inline int opp(int d) { return d ^ 1; }

typedef struct { int32_t x, y, z; } P3;   /* absolute block position (BlockPos) */
/* Inside the engine a position is its index in the box grid: x fastest, then z, then y. relative(d, k) = p + k*OFF[d].
   Safe because every written cell keeps a margin of MG cells to the box faces (checked in cmut, else code 254) and the
   engine never reads farther than 3 cells from a written/initial cell (a push line only continues through non-air). */
typedef int32_t Pos;
#ifndef BX
#define BX 16     /* box size in x (cells [ox, ox + BX)) */
#endif
#ifndef BY
#define BY 256    /* in y: [oy, oy + BY) */
#endif
#ifndef BZ
#define BZ 16     /* in z: [oz, oz + BZ) */
#endif
#define MG 6
#define NCELL ((long)BX * BY * BZ)
static const int32_t OFF[6] = {-(BX * BZ), BX * BZ, -BX, BX, -1, 1};
static inline Pos rel(Pos p, int d, int k) { return p + k * OFF[d]; }
static inline int peq(Pos a, Pos b) { return a == b; }

/* ------------------------------------------------------------------ Block: BS packed in a uint32 (equality = ==) */
enum { T_AIR, T_SAND, T_GLASS, T_TERRA, T_RSB, T_SLIME, T_HONEY, T_OBS, T_NOTE, T_LAMP, T_PISTON, T_HEAD, T_MOVING,
       T_TRAP, T_STICKY /* BType only */ };
enum { I_HARP, I_BASEDRUM, I_HAT, I_BASS };
typedef uint32_t BS;
#define TY(b) ((b) & 15u)
#define FA(b) (((b) >> 4) & 7u)
#define B1(b) (((b) >> 7) & 1u)
#define B2(b) (((b) >> 8) & 1u)
#define B3(b) (((b) >> 9) & 1u)
#define INS(b) (((b) >> 10) & 3u)
#define NOTEV(b) (((b) >> 12) & 31u)
static inline BS mk(int t, int f, int b1, int b2, int b3) { return (BS)t | (BS)f << 4 | (BS)b1 << 7 | (BS)b2 << 8 | (BS)b3 << 9; }
#define AIR ((BS)T_AIR)
#define RSB ((BS)T_RSB)
static inline BS OBS(int f, int pw) { return mk(T_OBS, f, pw, 0, 0); }
static inline BS NOTE(int i, int k, int pw) { return mk(T_NOTE, 0, pw, 0, 0) | (BS)i << 10 | (BS)k << 12; }
static inline BS LAMP(int lit) { return mk(T_LAMP, 0, lit, 0, 0); }
static inline BS PISTON(int sticky, int f, int ext) { return mk(T_PISTON, f, ext, sticky, 0); }
static inline BS HEAD(int sticky, int f, int sh) { return mk(T_HEAD, f, sh, sticky, 0); }
static inline BS MOVING(int sticky, int f) { return mk(T_MOVING, f, 0, sticky, 0); }
static inline BS TRAP(int f, int top, int open, int pw) { return mk(T_TRAP, f, pw, top, open); }

static inline int btype(BS b) { return TY(b) == T_PISTON && B2(b) ? T_STICKY : (int)TY(b); }
static inline int isAirB(BS b) { return b == AIR; }
static inline int hasBE(BS b) { return TY(b) == T_MOVING; }
static inline int conductor(BS b) { int t = TY(b); return t == T_SAND || t == T_TERRA || t == T_SLIME || t == T_NOTE || t == T_LAMP; }
static inline int signalB(BS b, int d) {
  if (TY(b) == T_OBS) return B1(b) && (int)FA(b) == d ? 15 : 0;
  return TY(b) == T_RSB ? 15 : 0;
}
static inline int directSignalB(BS b, int d) { return TY(b) == T_OBS && B1(b) && (int)FA(b) == d ? 15 : 0; }
static inline int instrument(BS b) {
  switch (TY(b)) { case T_GLASS: return I_HAT; case T_SAND: case T_OBS: case T_TERRA: return I_BASEDRUM;
                   case T_NOTE: return I_BASS; default: return I_HARP; }
}
static inline int facing(BS b) {
  int t = TY(b);
  return (t == T_PISTON || t == T_HEAD || t == T_MOVING || t == T_OBS || t == T_TERRA) ? (int)FA(b) : D_NORTH;
}
enum { PR_PUSHPULL, PR_PUSH, PR_IMMOVEABLE };
static inline int pushReaction(BS b) {
  int t = TY(b);
  return (t == T_PISTON || t == T_HEAD) ? PR_IMMOVEABLE : t == T_TERRA ? PR_PUSH : PR_PUSHPULL;
}
static inline int isStickyB(BS b) { return TY(b) == T_SLIME || TY(b) == T_HONEY; }
static inline int canStick(BS a, BS b) {
  if (TY(a) == T_HONEY && TY(b) == T_SLIME) return 0;
  if (TY(a) == T_SLIME && TY(b) == T_HONEY) return 0;
  return isStickyB(a) || isStickyB(b);
}

/* ------------------------------------------------------------------ State */
#define MAXTK 256
#define MAXEV 256
#define MAXUP 2048
#ifndef MAXBE
#define MAXBE (1 << 15)
#endif
#define MAXL 64

typedef struct { Pos pos; BS cached, moved; uint8_t dir, extending, source, progress, progressO, removed, hasLevel; int64_t lastTicked; } BE;
typedef struct { Pos pos; uint8_t type; int64_t trigger; int32_t sub; } STick;   /* prio = 0 always */
typedef struct { Pos pos; uint8_t type, b0, b1; } BEvent;
enum { U_SIMPLE, U_MULTI, U_SHAPE };
/* Queue entry, 8 bytes: p = position (grid index); w = kind:2 | a:4 | skip:3 | next:3 | flags:10 | limit:10.
   simple: a = source BType. multi: a = source BType, remaining directions = UPDATE_ORDER[next..] without `skip`
   (7 = none). shape: a = direction; Lean's nState / neighbourPos fields are not stored (updateShape ignores them).
   Limits (checked in uShape, else code 254): flags < 1024 (all ten Block flags), 0 <= limit < 1024 (MC starts at 512). */
typedef struct { Pos p; uint32_t w; } Upd;
#define UK(u) ((u).w & 3u)
#define UA(u) (((u).w >> 2) & 15u)
#define USKIP(u) (((u).w >> 6) & 7u)
#define UNEXT(u) (((u).w >> 9) & 7u)
#define UFLAGS(u) ((int)(((u).w >> 12) & 1023u))
#define ULIMIT(u) ((int)(((u).w >> 22) & 1023u))
typedef struct { BS bs; int32_t be, tk; } Cell;   /* world, beMap, tickerAt (-1 = none) */

typedef struct {
  Cell cell[NCELL];
  uint8_t touched[NCELL];
  int32_t tlist[NCELL]; int ntl;
  int32_t ox, oy, oz;
  int64_t gameTime; int32_t subTick;
  STick ticks[MAXTK]; int nticks;
  BEvent ev[MAXEV]; int nev;
  int handling;
  BE bes[MAXBE]; int nbes;
  int32_t wr[MAXBE]; int nwr;
  int32_t tickers[MAXBE]; int ntickers;
  int32_t pendingT[MAXBE]; int npend;
  int tickingBE;
  Upd stack[MAXUP]; int nstack;     /* top = stack[nstack-1] */
  Upd added[MAXUP]; int nadded;
  int64_t upCount;
  jmp_buf jb;
} St;

#define OOS(s) longjmp((s)->jb, 253)
#define OVF(s) longjmp((s)->jb, 254)

static inline P3 toP3(St *s, Pos i) { P3 q = {i % BX + s->ox, i / (BX * BZ) + s->oy, (i / BX) % BZ + s->oz}; return q; }
static inline int inner(Pos i) {   /* at least MG cells from every box face */
  int x = i % BX, z = (i / BX) % BZ, y = i / (BX * BZ);
  return x >= MG && x < BX - MG && z >= MG && z < BZ - MG && y >= MG && y < BY - MG;
}
static inline Pos toIx(St *s, P3 p) {
  long x = p.x - s->ox, y = p.y - s->oy, z = p.z - s->oz;
  if (x < 0 || x >= BX || y < 0 || y >= BY || z < 0 || z >= BZ || !inner((Pos)((y * BZ + z) * BX + x))) OVF(s);
  return (Pos)((y * BZ + z) * BX + x);
}
static inline uint32_t bucket(St *s, uint32_t cap, Pos i) {
  P3 p = toP3(s, i);
  uint32_t h = (uint32_t)(((int64_t)p.y + (int64_t)p.z * 31) * 31 + p.x);
  return (h ^ (h >> 16)) % cap;
}
static const Cell AIRCELL = {AIR, -1, -1};
static inline const Cell *cget(St *s, Pos p) { return &s->cell[p]; }
static inline Cell *cmut(St *s, Pos p) {
  int i = p;
  if (!s->touched[i] && !inner(i)) OVF(s);
  if (!s->touched[i]) { s->touched[i] = 1; s->tlist[s->ntl++] = i; }
  return &s->cell[i];
}
static inline BS get(St *s, Pos p) { return cget(s, p)->bs; }

static int hasTick(St *s, Pos p, int t) {
  for (int i = 0; i < s->nticks; i++) if (s->ticks[i].type == t && peq(s->ticks[i].pos, p)) return 1;
  return 0;
}
static int directSignalTo(St *s, Pos p) {
  int m = 0;
  for (int d = 0; d < 6; d++) { int v = directSignalB(get(s, rel(p, d, 1)), d); if (v > m) m = v; }
  return m;
}
static int signalAt(St *s, Pos p, int d) {
  BS st = get(s, p);
  int a = signalB(st, d);
  if (conductor(st)) { int b = directSignalTo(s, p); return a > b ? a : b; }
  return a;
}
static inline int hasSignal(St *s, Pos p, int d) { return signalAt(s, p, d) > 0; }
static int hasNeighborSignal(St *s, Pos p) {
  for (int d = 0; d < 6; d++) if (hasSignal(s, rel(p, d, 1), d)) return 1;
  return 0;
}
static int pistonSignal(St *s, Pos p, int f) {
  for (int d = 0; d < 6; d++) if (d != f && hasSignal(s, rel(p, d, 1), d)) return 1;
  if (hasSignal(s, p, D_DOWN)) return 1;
  Pos u = rel(p, D_UP, 1);
  for (int d = 0; d < 6; d++) if (d != D_DOWN && hasSignal(s, rel(u, d, 1), d)) return 1;
  return 0;
}
static int isPushable(BS st, int dir, int allowDestroy, int conn) {
  (void)allowDestroy;   /* popped never arises */
  if (isAirB(st)) return 1;
  if (TY(st) == T_PISTON) return B1(st) ? 0 : !hasBE(st);
  if (TY(st) == T_MOVING) return 0;                        /* unbreakable */
  switch (pushReaction(st)) { case PR_IMMOVEABLE: return 0; case PR_PUSH: return dir == conn; default: return !hasBE(st); }
}
static int fittingBase(BS head, BS base) {
  return TY(head) == T_HEAD && TY(base) == T_PISTON && B1(base) && B2(head) == B2(base) && FA(head) == FA(base);
}
static int headSurvives(St *s, BS head, Pos p) {
  BS base = get(s, rel(p, opp(facing(head)), 1));
  return fittingBase(head, base) || (TY(base) == T_MOVING && (int)FA(base) == facing(head));
}
static int noteInstrument(St *s, Pos p) {
  (void)instrument(get(s, rel(p, D_UP, 1)));   /* worksAbove is false for every instrument of the model's blocks */
  return instrument(get(s, rel(p, D_DOWN, 1)));
}

/* ------------------------------------------------------------------ Resolver */
typedef struct { Pos push[MAXL]; int np; Pos destroy[MAXL]; int nd; } RSt;
typedef struct { Pos pistonPos; int pistonDir, pushDir, extending; } RCtx;
enum { R_NONE = -1, R_FALSE = 0, R_TRUE = 1 };
#define RESOLVER_FUEL 4096

static int idxOf(RSt *r, Pos p) { for (int i = 0; i < r->np; i++) if (peq(r->push[i], p)) return i; return -1; }
static void reorder(RSt *r, int blocksAdded, int cp) {
  int n = r->np; Pos o[MAXL]; int k = 0;
  int a = n - blocksAdded < 0 ? 0 : n - blocksAdded;
  int c = n - blocksAdded - cp; if (n - blocksAdded < 0) c = 0; if (c < 0) c = 0;
  for (int i = 0; i < cp && i < n; i++) o[k++] = r->push[i];
  for (int i = a; i < n; i++) o[k++] = r->push[i];
  for (int i = cp; i < n && i < cp + c; i++) o[k++] = r->push[i];
  if (k > MAXL) abort();
  memcpy(r->push, o, sizeof(Pos) * k); r->np = k;
}
/* returns -2 = none, -1 = some none, >= 0 = some (some blockCount) */
static int stickyChain(St *s, RCtx *c, int size, Pos start, int k, BS ns, int blockCount) {
  for (;;) {
    if (k == 0) return -2;
    if (!isStickyB(ns)) return blockCount;
    Pos pos = rel(start, opp(c->pushDir), blockCount);
    BS ns2 = get(s, pos);
    if (isAirB(ns2) || !canStick(ns, ns2) || !isPushable(ns2, c->pushDir, 0, opp(c->pushDir)) || peq(pos, c->pistonPos))
      return blockCount;
    if (blockCount + 1 + size > 12) return -1;
    k--; ns = ns2; blockCount++;
  }
}
static int addBlockLine(St *s, RCtx *c, int n, RSt *r, Pos start, int dir);
static int forward(St *s, RCtx *c, int n, RSt *r, Pos start, int blocksAdded, int i);
static int branchLoop(St *s, RCtx *c, int n, RSt *r, int j, int last);
static int addBranching(St *s, RCtx *c, int n, RSt *r, Pos from);
static int dirLoop(St *s, RCtx *c, int n, RSt *r, Pos from, BS fs, int di);

static int addBlockLine(St *s, RCtx *c, int n, RSt *r, Pos start, int dir) {
  if (n == 0) return R_NONE;
  n--;
  BS ns = get(s, start);
  if (isAirB(ns)) return R_TRUE;
  if (!isPushable(ns, c->pushDir, 0, dir)) return R_TRUE;
  if (peq(start, c->pistonPos)) return R_TRUE;
  if (idxOf(r, start) >= 0) return R_TRUE;
  if (1 + r->np > 12) return R_FALSE;
  int bc = stickyChain(s, c, r->np, start, 16, ns, 1);
  if (bc == -2) return R_NONE;
  if (bc == -1) return R_FALSE;
  for (int i = bc - 1; i >= 0; i--) { if (r->np >= MAXL) OVF(s); r->push[r->np++] = rel(start, opp(c->pushDir), i); }
  return forward(s, c, n, r, start, bc, 1);
}
static int forward(St *s, RCtx *c, int n, RSt *r, Pos start, int blocksAdded, int i) {
  for (;;) {
    if (n == 0) return R_NONE;
    n--;
    Pos pos = rel(start, c->pushDir, i);
    int cp = idxOf(r, pos);
    if (cp >= 0) { reorder(r, blocksAdded, cp); return branchLoop(s, c, n, r, 0, cp + blocksAdded); }
    BS ns = get(s, pos);
    if (isAirB(ns)) return R_TRUE;
    if (!isPushable(ns, c->pushDir, 1, c->pushDir) || peq(pos, c->pistonPos)) return R_FALSE;
    if (r->np >= 12) return R_FALSE;
    r->push[r->np++] = pos; blocksAdded++; i++;
  }
}
static int branchLoop(St *s, RCtx *c, int n, RSt *r, int j, int last) {
  for (;;) {
    if (n == 0) return R_NONE;
    n--;
    if (j > last) return R_TRUE;
    if (j >= r->np) return R_NONE;
    Pos bp = r->push[j];
    if (isStickyB(get(s, bp))) { int v = addBranching(s, c, n, r, bp); if (v != R_TRUE) return v; }
    j++;
  }
}
static int addBranching(St *s, RCtx *c, int n, RSt *r, Pos from) {
  if (n == 0) return R_NONE;
  return dirLoop(s, c, n - 1, r, from, get(s, from), 0);
}
static int dirLoop(St *s, RCtx *c, int n, RSt *r, Pos from, BS fs, int di) {
  for (;;) {
    if (n == 0) return R_NONE;
    if (di == 6) return R_TRUE;
    n--;
    int d = di;   /* Dir.values = D,U,N,S,W,E */
    if (AXIS[d] != AXIS[c->pushDir]) {
      Pos np = rel(from, d, 1);
      if (canStick(get(s, np), fs)) { int v = addBlockLine(s, c, n, r, np, d); if (v != R_TRUE) return v; }
    }
    di++;
  }
}
static int resolveLoop(St *s, RCtx *c, int k, RSt *r, int i) {
  for (;;) {
    if (k == 0) return R_NONE;
    k--;
    if (i >= r->np) return R_TRUE;
    Pos pos = r->push[i];
    if (isStickyB(get(s, pos))) { int v = addBranching(s, c, RESOLVER_FUEL, r, pos); if (v != R_TRUE) return v; }
    i++;
  }
}
static int resolve(St *s, Pos pistonPos, int dir, int extending, RSt *r) {
  RCtx c = {pistonPos, dir, extending ? dir : opp(dir), extending};
  r->np = r->nd = 0;
  Pos start = extending ? rel(pistonPos, dir, 1) : rel(pistonPos, dir, 2);
  BS ns = get(s, start);
  if (!isPushable(ns, c.pushDir, 0, c.pistonDir)) return R_FALSE;   /* popped never arises */
  int v = addBlockLine(s, &c, RESOLVER_FUEL, r, start, c.pushDir);
  if (v != R_TRUE) return v;
  return resolveLoop(s, &c, 64, r, 0);
}

/* ------------------------------------------------------------------ HashOrder */
/* order[] gets indices into entries; returns count, or -1 = treeify (oos) */
static int hmIterOrder(St *s, Pos *keys, int ne, Pos *removed, int nr, int *order) {
  uint32_t cap = 16, thr = 12, size = 0;
  for (int i = 0; i < ne; i++) {
    int k = 0;
    for (int j = 0; j < i; j++) if (bucket(s, cap, keys[j]) == bucket(s, cap, keys[i])) k++;
    uint32_t c1 = cap;
    if (k >= 8) { if (cap < 64) c1 = cap * 2; else return -1; }
    uint32_t thr1 = c1 == cap ? thr : thr * (c1 / cap);
    size++;
    if (size > thr1) { cap = c1 * 2; thr = thr1 * 2; } else { cap = c1; thr = thr1; }
  }
  int m = 0;
  for (int i = 0; i < ne; i++) {
    int rm = 0;
    for (int j = 0; j < nr; j++) if (peq(removed[j], keys[i])) { rm = 1; break; }
    if (!rm) order[m++] = i;
  }
  for (int a = 1; a < m; a++) {        /* stable insertion sort by bucket, index already increasing */
    int v = order[a]; uint32_t bv = bucket(s, cap, keys[v]); int b = a - 1;
    while (b >= 0 && bucket(s, cap, keys[order[b]]) > bv) { order[b + 1] = order[b]; b--; }
    order[b + 1] = v;
  }
  return m;
}

/* ------------------------------------------------------------------ ghost log (generic mode only, `LOGON`) */
static int LOGON;
static char *LB; static size_t LBn, LBcap;
static void lput(const char *t) {
  size_t k = strlen(t);
  if (LBn + k + 2 > LBcap) { LBcap = (LBn + k + 2) * 2; LB = realloc(LB, LBcap); }
  if (LBn) LB[LBn++] = ',';
  memcpy(LB + LBn, t, k); LBn += k; LB[LBn] = 0;
}
static const char *DSTR[6] = {"down", "up", "north", "south", "west", "east"};
static const char *BTSTR[15] = {"air", "sandstone", "glass", "cyan_glazed_terracotta", "redstone_block", "slime_block",
  "honey_block", "observer", "note_block", "redstone_lamp", "piston", "piston_head", "moving_piston", "iron_trapdoor",
  "sticky_piston"};
static const char *ISTR[4] = {"harp", "basedrum", "hat", "bass"};
#define TF(b) ((b) ? "true" : "false")
static void bsStr(BS b, char *o) {
  switch (TY(b)) {
  case T_TERRA: sprintf(o, "cyan_glazed_terracotta[facing=%s]", DSTR[FA(b)]); break;
  case T_OBS: sprintf(o, "observer[facing=%s,powered=%s]", DSTR[FA(b)], TF(B1(b))); break;
  case T_NOTE: sprintf(o, "note_block[instrument=%s,note=%u,powered=%s]", ISTR[INS(b)], NOTEV(b), TF(B1(b))); break;
  case T_LAMP: sprintf(o, "redstone_lamp[lit=%s]", TF(B1(b))); break;
  case T_PISTON: sprintf(o, "%s[extended=%s,facing=%s]", B2(b) ? "sticky_piston" : "piston", TF(B1(b)), DSTR[FA(b)]); break;
  case T_HEAD: sprintf(o, "piston_head[facing=%s,short=%s,type=%s]", DSTR[FA(b)], TF(B1(b)), B2(b) ? "sticky" : "normal"); break;
  case T_MOVING: sprintf(o, "moving_piston[facing=%s,type=%s]", DSTR[FA(b)], B2(b) ? "sticky" : "normal"); break;
  case T_TRAP: sprintf(o, "iron_trapdoor[facing=%s,half=%s,open=%s,powered=%s]", DSTR[FA(b)], B2(b) ? "top" : "bottom",
                       TF(B3(b)), TF(B1(b))); break;
  default: strcpy(o, BTSTR[TY(b)]);
  }
}

/* ------------------------------------------------------------------ Engine primitives */
static void writeCell(St *s, Pos p, BS v) {
  Cell *c = cmut(s, p);
  if (LOGON) { char a[96], b[96], t[256]; bsStr(c->bs, a); bsStr(v, b);
    P3 q = toP3(s, p); sprintf(t, "[\"w\",%d,%d,%d,\"%s\",\"%s\"]", q.x, q.y, q.z, a, b); lput(t); }
  c->bs = v;
}
static void scheduleTick(St *s, Pos p, int t, int delay) {
  int acc = !hasTick(s, p, t);
  int sub = s->subTick++;
  if (LOGON) { char m[160]; P3 q = toP3(s, p); sprintf(m, "[\"s\",%d,%d,%d,\"%s\",%lld,0,%s]", q.x, q.y, q.z, BTSTR[t],
                                   (long long)(s->gameTime + delay), TF(acc)); lput(m); }
  if (acc) {
    if (s->nticks >= MAXTK) OVF(s);
    STick k = {p, (uint8_t)t, s->gameTime + delay, sub};
    s->ticks[s->nticks++] = k;
  }
}
static void blockEvent(St *s, Pos p, int type, int b0, int b1) {
  int acc = 1;
  for (int i = 0; i < s->nev; i++)
    if (peq(s->ev[i].pos, p) && s->ev[i].type == type && s->ev[i].b0 == b0 && s->ev[i].b1 == b1) acc = 0;
  if (LOGON) { char m[160]; P3 q = toP3(s, p); sprintf(m, "[\"e\",%d,%d,%d,\"%s\",%d,%d,%s]", q.x, q.y, q.z, BTSTR[type], b0, b1, TF(acc)); lput(m); }
  if (!acc) return;
  if (s->nev >= MAXEV) OVF(s);
  BEvent e = {p, (uint8_t)type, (uint8_t)b0, (uint8_t)b1};
  s->ev[s->nev++] = e;
}
static int getBE(St *s, Pos p) {
  int id = cget(s, p)->be;
  if (id < 0) return -1;
  if (s->bes[id].removed) { cmut(s, p)->be = -1; return -1; }
  return id;
}
static void removeTicker(St *s, Pos p) {
  int w = cget(s, p)->tk;
  if (w >= 0) { cmut(s, p)->tk = -1; s->wr[w] = -1; }
}
static void removeBlockEntity(St *s, Pos p) {
  int id = cget(s, p)->be;
  if (id >= 0) { cmut(s, p)->be = -1; s->bes[id].removed = 1; }
  removeTicker(s, p);
}
static void updateTicker(St *s, int id) {
  BE *be = &s->bes[id];
  if (TY(be->cached) == T_MOVING) {
    int w = cget(s, be->pos)->tk;
    if (w >= 0) s->wr[w] = id;
    else {
      if (s->nwr >= MAXBE) OVF(s);
      w = s->nwr; s->wr[s->nwr++] = id;
      cmut(s, be->pos)->tk = w;
      if (s->tickingBE) s->pendingT[s->npend++] = w; else s->tickers[s->ntickers++] = w;
    }
  } else removeTicker(s, be->pos);
}
static int newBE(St *s, Pos p, BS cached, BS moved, int dir, int ext, int src) {
  if (s->nbes >= MAXBE) OVF(s);
  BE b = {p, cached, moved, (uint8_t)dir, (uint8_t)ext, (uint8_t)src, 0, 0, 0, 0, 0};
  if (LOGON) { char m[256], a[96]; bsStr(moved, a);
    sprintf(m, "[\"be\",%d,%d,%d,%d,\"%s\",\"%s\",%s,%s]", s->nbes, toP3(s, p).x, toP3(s, p).y, toP3(s, p).z, a, DSTR[dir], TF(ext), TF(src)); lput(m); }
  s->bes[s->nbes] = b;
  return s->nbes++;
}
static void setBlockEntity(St *s, int id) {
  BE *be = &s->bes[id];
  BS st = get(s, be->pos);
  if (hasBE(st)) {
    be->cached = st; be->hasLevel = 1; be->removed = 0;
    int prev = cget(s, be->pos)->be;
    cmut(s, be->pos)->be = id;
    if (prev >= 0 && prev != id) s->bes[prev].removed = 1;
  }
  updateTicker(s, id);
}
static BS updateShape(St *s, BS st, Pos p, int d) {
  switch (TY(st)) {
  case T_OBS:
    if (!B1(st) && (int)FA(st) == d && !hasTick(s, p, T_OBS)) scheduleTick(s, p, T_OBS, 2);
    return st;
  case T_HEAD:
    if (opp(d) == facing(st) && !headSurvives(s, st, p)) return AIR;
    return st;
  case T_NOTE:
    if (AXIS[d] == 1) return NOTE(noteInstrument(s, p), NOTEV(st), B1(st));
    return st;
  default: return st;
  }
}
static BS updateFromNeighbourShapes(St *s, BS st, Pos p) {
  for (int i = 0; i < 6; i++) { int d = SHAPE_ORDER[i]; (void)get(s, rel(p, d, 1)); st = updateShape(s, st, p, d); }
  return st;
}
static void playNote(St *s, BS st, Pos p) {
  if (TY(st) == T_NOTE && isAirB(get(s, rel(p, D_UP, 1)))) blockEvent(s, p, T_NOTE, 0, 0);
}

/* ------------------------------------------------------------------ Engine (fuelled) */
static int setBlock(St *s, int n, Pos p, BS st, int flags, int limit);
static int chunkSet(St *s, int n, Pos p, BS st, int flags, BS *old);
static void onPlace(St *s, int n, BS st, Pos p, BS old);
static void affectRemoval(St *s, int n, BS st, Pos p);
static void neighborChanged(St *s, int n, BS st, Pos p, int src);
static void updateOrDestroy(St *s, int n, BS old, BS nw, Pos p, int flags, int limit);
static int destroyBlock(St *s, int n, Pos p, int limit);
static void updateNeighborsAt(St *s, int n, Pos p, int blk);
static void updateNeighbourShapes(St *s, int n, BS st, Pos p, int flags, int limit);
static void addAndRun(St *s, int n, Upd u);
static void runUpdates(St *s, int n);
static void innerRun(St *s, int n);
static int runNext(St *s, int n, Upd *u);
static void updateNeighborsInFront(St *s, int n, Pos p, BS st);
static void checkIfExtend(St *s, int n, Pos p, BS st);
static int triggerEvent(St *s, int n, BS st, Pos p, int b0, int b1);
static int moveBlocks(St *s, int n, Pos pistonPos, int dir, int sticky, int extending);
static void beFinalTick(St *s, int n, int id);
static void beTick(St *s, int n, int id);
static void blockTick(St *s, int n, Pos p, int t);

static inline int bit(int flags, int k) { return (flags & k) != 0; }
static inline int clr(int flags, int k) { return flags & ~k; }
static inline Upd uSimple(Pos p, int src) { Upd u = {p, U_SIMPLE | (uint32_t)src << 2}; return u; }
static inline Upd uMulti(Pos p, int blk, int skip) {   /* skip = -1: none */
  uint32_t sk = skip < 0 ? 7u : (uint32_t)skip, next = UPDATE_ORDER[0] == sk ? 1u : 0u;
  Upd u = {p, U_MULTI | (uint32_t)blk << 2 | sk << 6 | next << 9}; return u;
}
static inline Upd uShape(St *s, int dir, Pos p, int flags, int limit) {
  if ((unsigned)flags >= 1024u || (unsigned)limit >= 1024u) OVF(s);
  Upd u = {p, U_SHAPE | (uint32_t)dir << 2 | (uint32_t)flags << 12 | (uint32_t)limit << 22}; return u;
}

static int setBlock(St *s, int n, Pos p, BS st, int flags, int limit) {
  if (n == 0) OOS(s);
  n--;
  BS old;
  if (!chunkSet(s, n, p, st, flags, &old)) return 0;
  if (get(s, p) == st) {
    if (bit(flags, 1)) updateNeighborsAt(s, n, p, btype(old));
    if (!bit(flags, 16) && limit > 0) updateNeighbourShapes(s, n, st, p, clr(flags, 33), limit - 1);
  }
  return 1;
}
static int chunkSet(St *s, int n, Pos p, BS st, int flags, BS *oldOut) {
  if (n == 0) OOS(s);
  n--;
  BS old = get(s, p);
  if (old == st) return 0;
  writeCell(s, p, st);
  int changed = btype(old) != btype(st);
  int moved = bit(flags, 64);
  if (changed && hasBE(old)) {
    if (!bit(flags, 256)) { int id = getBE(s, p); if (id >= 0) beFinalTick(s, n, id); }
    removeBlockEntity(s, p);
  }
  if (changed && (bit(flags, 1) || moved)) affectRemoval(s, n, old, p);
  if (btype(get(s, p)) != btype(st)) return 0;
  if (!bit(flags, 512)) onPlace(s, n, st, p, old);
  if (hasBE(st) && btype(get(s, p)) == btype(st)) {
    int id = getBE(s, p);
    if (id >= 0) { s->bes[id].cached = st; updateTicker(s, id); }
  }
  *oldOut = old;
  return 1;
}
static void onPlace(St *s, int n, BS st, Pos p, BS old) {
  if (n == 0) OOS(s);
  n--;
  if (TY(st) == T_PISTON) {
    if (btype(old) != btype(st) && getBE(s, p) < 0) checkIfExtend(s, n, p, st);
  } else if (TY(st) == T_OBS && B1(st)) {
    if (btype(old) != T_OBS && !hasTick(s, p, T_OBS)) {
      BS ns = OBS(FA(st), 0);
      setBlock(s, n, p, ns, 18, 512);
      updateNeighborsInFront(s, n, p, ns);
    }
  }
}
static void affectRemoval(St *s, int n, BS st, Pos p) {
  if (n == 0) OOS(s);
  n--;
  if (TY(st) == T_OBS && B1(st)) {
    if (hasTick(s, p, T_OBS)) updateNeighborsInFront(s, n, p, OBS(FA(st), 0));
  } else if (TY(st) == T_HEAD) {
    Pos bp = rel(p, opp(facing(st)), 1);
    if (fittingBase(st, get(s, bp))) destroyBlock(s, n, bp, 512);
  }
}
static void neighborChanged(St *s, int n, BS st, Pos p, int src) {
  if (n == 0) OOS(s);
  n--;
  switch (TY(st)) {
  case T_PISTON: checkIfExtend(s, n, p, st); break;
  case T_HEAD: if (headSurvives(s, st, p)) addAndRun(s, n, uSimple(rel(p, opp(facing(st)), 1), src)); break;
  case T_LAMP: {
    int lit = B1(st), sig = hasNeighborSignal(s, p);
    if (lit != sig) { if (lit) scheduleTick(s, p, T_LAMP, 4); else setBlock(s, n, p, LAMP(1), 2, 512); }
    break; }
  case T_NOTE: {
    int sig = hasNeighborSignal(s, p);
    if (sig != (int)B1(st)) { if (sig) playNote(s, st, p); setBlock(s, n, p, NOTE(INS(st), NOTEV(st), sig), 3, 512); }
    break; }
  case T_TRAP: {
    int sig = hasNeighborSignal(s, p);
    if (sig != (int)B1(st)) setBlock(s, n, p, TRAP(FA(st), B2(st), sig, sig), 2, 512);
    break; }
  default: break;
  }
}
static void updateOrDestroy(St *s, int n, BS old, BS nw, Pos p, int flags, int limit) {
  if (n == 0) OOS(s);
  n--;
  if (nw != old) {
    if (isAirB(nw)) destroyBlock(s, n, p, limit);
    else setBlock(s, n, p, nw, clr(flags, 32), limit);
  }
}
static int destroyBlock(St *s, int n, Pos p, int limit) {
  if (n == 0) OOS(s);
  n--;
  if (isAirB(get(s, p))) return 0;
  return setBlock(s, n, p, AIR, 3, limit);
}
static void updateNeighborsAt(St *s, int n, Pos p, int blk) {
  if (n == 0) OOS(s);
  addAndRun(s, n - 1, uMulti(p, blk, -1));
}
static void updateNeighbourShapes(St *s, int n, BS st, Pos p, int flags, int limit) {
  (void)st;   /* Lean passes the new state; updateShape never reads it */
  if (n == 0) OOS(s);
  n--;
  for (int i = 0; i < 6; i++) { int d = SHAPE_ORDER[i]; addAndRun(s, n, uShape(s, opp(d), rel(p, d, 1), flags, limit)); }
}
static void addAndRun(St *s, int n, Upd u) {
  if (n == 0) OOS(s);
  n--;
  int running = s->upCount > 0;
  s->upCount++;
  if (running) { if (s->nadded >= MAXUP) OVF(s); s->added[s->nadded++] = u; }
  else { if (s->nstack >= MAXUP) OVF(s); s->stack[s->nstack++] = u; }
  if (!running) runUpdates(s, n);
}
static void runUpdates(St *s, int n) {
  for (;;) {
    if (n == 0) OOS(s);
    n--;
    if (s->nstack == 0 && s->nadded == 0) { s->upCount = 0; return; }
    if (s->nstack + s->nadded > MAXUP) OVF(s);
    for (int i = s->nadded - 1; i >= 0; i--) s->stack[s->nstack++] = s->added[i];   /* added[0] ends on top */
    s->nadded = 0;
    innerRun(s, n);
  }
}
static void innerRun(St *s, int n) {
  for (;;) {
    if (n == 0) OOS(s);
    n--;
    if (s->nstack == 0) return;
    /* in place: while runNext runs, upCount > 0, so new updates go to `added`, never to `stack` */
    if (!runNext(s, n, &s->stack[s->nstack - 1])) { s->nstack--; return; }
    if (s->nadded != 0) return;
  }
}
static int runNext(St *s, int n, Upd *u) {
  if (n == 0) OOS(s);
  n--;
  switch (UK(*u)) {
  case U_SIMPLE: neighborChanged(s, n, get(s, u->p), u->p, UA(*u)); return 0;
  case U_MULTI: {
    uint32_t next = UNEXT(*u), sk = USKIP(*u);
    if (next >= 6) return 0;
    Pos np = rel(u->p, UPDATE_ORDER[next], 1);
    next++;
    if (next < 6 && UPDATE_ORDER[next] == sk) next++;
    u->w = (u->w & ~(7u << 9)) | next << 9;
    neighborChanged(s, n, get(s, np), np, UA(*u));
    return next < 6; }
  default: {
    BS cur = get(s, u->p);
    BS nw = updateShape(s, cur, u->p, UA(*u));
    updateOrDestroy(s, n, cur, nw, u->p, UFLAGS(*u), ULIMIT(*u));
    return 0; }
  }
}
static void updateNeighborsInFront(St *s, int n, Pos p, BS st) {
  if (n == 0) OOS(s);
  n--;
  int d = facing(st);
  Pos op = rel(p, opp(d), 1);
  addAndRun(s, n, uSimple(op, T_OBS));
  addAndRun(s, n, uMulti(op, T_OBS, d));
}
static void checkIfExtend(St *s, int n, Pos p, BS st) {
  if (n == 0) OOS(s);
  if (TY(st) != T_PISTON) return;
  int dir = FA(st), extended = B1(st);
  int ext = pistonSignal(s, p, dir);
  if (ext && !extended) {
    RSt r;
    int v = resolve(s, p, dir, 1, &r);
    if (v == R_NONE) OOS(s);
    if (v == R_TRUE) blockEvent(s, p, btype(st), 0, dir);
  } else if (!ext && extended) {
    Pos pp = rel(p, dir, 2);
    int ev = 1;
    BS m = get(s, pp);
    if (TY(m) == T_MOVING && (int)FA(m) == dir) {
      int id = getBE(s, pp);
      if (id >= 0) {
        BE *be = &s->bes[id];
        if (be->extending && (be->progressO < 1 || s->gameTime == be->lastTicked || s->handling)) ev = 2;
      }
    }
    blockEvent(s, p, btype(st), ev, dir);
  }
}
static int triggerEvent(St *s, int n, BS st, Pos p, int b0, int b1) {
  if (n == 0) OOS(s);
  n--;
  if (TY(st) == T_PISTON) {
    int sticky = B2(st), dir = FA(st);
    BS extendedState = PISTON(sticky, dir, 1);
    int sig = pistonSignal(s, p, dir);
    if (sig && (b0 == 1 || b0 == 2)) { setBlock(s, n, p, extendedState, 2, 512); return 0; }
    if (!sig && b0 == 0) return 0;
    if (b0 == 0) {
      if (!moveBlocks(s, n, p, dir, sticky, 1)) return 0;
      setBlock(s, n, p, extendedState, 67, 512);
      return 1;
    } else if (b0 == 1 || b0 == 2) {
      int id0 = getBE(s, rel(p, dir, 1));
      if (id0 >= 0) beFinalTick(s, n, id0);
      BS mp = MOVING(sticky, dir);
      setBlock(s, n, p, mp, 276, 512);
      int id = newBE(s, p, mp, PISTON(sticky, (b1 & 7) % 6, 0), dir, 0, 1);
      setBlockEntity(s, id);
      updateNeighborsAt(s, n, p, T_MOVING);
      updateNeighbourShapes(s, n, mp, p, 2, 512);
      if (sticky) {
        Pos two = rel(p, dir, 2);
        BS ms = get(s, two);
        int piece = 0;
        if (TY(ms) == T_MOVING) {
          int j = getBE(s, two);
          if (j >= 0) { BE *e = &s->bes[j]; if (e->dir == dir && e->extending) { beFinalTick(s, n, j); piece = 1; } }
        }
        if (!piece) {
          if (b0 != 1 || isAirB(ms) || !isPushable(ms, opp(dir), 0, dir) ||
              (pushReaction(ms) != PR_PUSHPULL && btype(ms) != T_PISTON && btype(ms) != T_STICKY))
            setBlock(s, n, rel(p, dir, 1), AIR, 3, 512);
          else moveBlocks(s, n, p, dir, sticky, 0);
        }
      } else setBlock(s, n, rel(p, dir, 1), AIR, 3, 512);
      return 1;
    }
    return 1;
  }
  if (TY(st) == T_NOTE) return 1;
  if (TY(st) == T_MOVING) { (void)getBE(s, p); return 0; }
  return 0;
}
static int moveBlocks(St *s, int n, Pos pistonPos, int dir, int sticky, int extending) {
  if (n == 0) OOS(s);
  n--;
  Pos armPos = rel(pistonPos, dir, 1);
  if (!extending && TY(get(s, armPos)) == T_HEAD) setBlock(s, n, armPos, AIR, 276, 512);
  RSt r;
  int v = resolve(s, pistonPos, dir, extending, &r);
  if (v == R_NONE) OOS(s);
  if (v == R_FALSE) return 0;
  BS shapes[MAXL];
  for (int i = 0; i < r.np; i++) shapes[i] = get(s, r.push[i]);
  int pushDir = extending ? dir : opp(dir);
  BS toUpdate[2 * MAXL]; int nu = 0;
  Pos removed[MAXL + 1]; int nr = 0;
  for (int i = r.nd - 1; i >= 0; i--) {
    BS st = get(s, r.destroy[i]);
    setBlock(s, n, r.destroy[i], AIR, 18, 512);
    toUpdate[nu++] = st;
  }
  for (int i = r.np - 1; i >= 0; i--) {
    Pos pos = r.push[i];
    BS bs = get(s, pos);
    Pos dest = rel(pos, pushDir, 1);
    removed[nr++] = dest;
    BS actual = MOVING(0, dir);
    setBlock(s, n, dest, actual, 324, 512);
    int id = newBE(s, dest, actual, shapes[i], dir, extending, 0);
    setBlockEntity(s, id);
    toUpdate[nu++] = bs;
  }
  if (extending) {
    BS headSt = HEAD(sticky, dir, 0), mp = MOVING(sticky, dir);
    removed[nr++] = armPos;
    setBlock(s, n, armPos, mp, 324, 512);
    int id = newBE(s, armPos, mp, headSt, dir, 1, 1);
    setBlockEntity(s, id);
  }
  int order[MAXL];
  int m = hmIterOrder(s, r.push, r.np, removed, nr, order);
  if (m < 0) OOS(s);
  for (int i = 0; i < m; i++) setBlock(s, n, r.push[order[i]], AIR, 82, 512);
  for (int i = 0; i < m; i++) updateNeighbourShapes(s, n, AIR, r.push[order[i]], 2, 512);
  int idx = 0;
  for (int i = r.nd - 1; i >= 0; i--) {
    BS st = idx < nu ? toUpdate[idx] : AIR; idx++;
    affectRemoval(s, n, st, r.destroy[i]);
    updateNeighborsAt(s, n, r.destroy[i], btype(st));
  }
  for (int i = r.np - 1; i >= 0; i--) {
    updateNeighborsAt(s, n, r.push[i], btype(idx < nu ? toUpdate[idx] : AIR));
    idx++;
  }
  if (extending) updateNeighborsAt(s, n, armPos, T_HEAD);
  return 1;
}
static void beFinalTick(St *s, int n, int id) {
  if (n == 0) OOS(s);
  n--;
  BE be = s->bes[id];
  if (be.hasLevel && be.progressO < 2) {
    s->bes[id].progress = 2; s->bes[id].progressO = 2;
    removeBlockEntity(s, be.pos);
    s->bes[id].removed = 1;
    if (TY(get(s, be.pos)) == T_MOVING) {
      BS ns = be.source ? AIR : updateFromNeighbourShapes(s, be.moved, be.pos);
      setBlock(s, n, be.pos, ns, 3, 512);
      addAndRun(s, n, uSimple(be.pos, btype(ns)));
    }
  }
}
static void beTick(St *s, int n, int id) {
  if (n == 0) OOS(s);
  n--;
  s->bes[id].lastTicked = s->gameTime;
  s->bes[id].progressO = s->bes[id].progress;
  BE be = s->bes[id];
  if (be.progressO >= 2) {
    removeBlockEntity(s, be.pos);
    s->bes[id].removed = 1;
    if (TY(get(s, be.pos)) == T_MOVING) {
      BS ns = updateFromNeighbourShapes(s, be.moved, be.pos);
      if (isAirB(ns)) {
        setBlock(s, n, be.pos, be.moved, 340, 512);
        updateOrDestroy(s, n, be.moved, ns, be.pos, 3, 512);
      } else {
        setBlock(s, n, be.pos, ns, 67, 512);
        addAndRun(s, n, uSimple(be.pos, btype(ns)));
      }
    }
  } else {
    int v = s->bes[id].progress + 1; s->bes[id].progress = v > 2 ? 2 : v;
  }
}
static void blockTick(St *s, int n, Pos p, int t) {
  if (n == 0) OOS(s);
  n--;
  BS st = get(s, p);
  if (btype(st) != t) return;
  if (TY(st) == T_OBS) {
    if (B1(st)) setBlock(s, n, p, OBS(FA(st), 0), 2, 512);
    else { setBlock(s, n, p, OBS(FA(st), 1), 2, 512); scheduleTick(s, p, T_OBS, 2); }
    updateNeighborsInFront(s, n, p, st);
  } else if (st == LAMP(1)) {
    if (!hasNeighborSignal(s, p)) setBlock(s, n, p, LAMP(0), 2, 512);
  }
}

/* ------------------------------------------------------------------ Tick */
static void blockTicksPhase(St *s, int n) {
  int64_t gt = s->gameTime;
  STick due[MAXTK]; int nd = 0, keep = 0;
  for (int i = 0; i < s->nticks; i++) {
    if (s->ticks[i].trigger <= gt) due[nd++] = s->ticks[i]; else s->ticks[keep++] = s->ticks[i];
  }
  for (int i = 0; i < nd; i++) if (due[i].trigger != gt) OOS(s);
  s->nticks = keep;
  for (int a = 1; a < nd; a++) {   /* stable sort by sub (prio = 0) */
    STick v = due[a]; int b = a - 1;
    while (b >= 0 && due[b].sub > v.sub) { due[b + 1] = due[b]; b--; }
    due[b + 1] = v;
  }
  for (int i = 0; i < nd; i++) blockTick(s, n, due[i].pos, due[i].type);
}
static void runBlockEvents(St *s, int n) {
  for (;;) {
    if (n == 0) OOS(s);
    n--;
    if (s->nev == 0) return;
    BEvent e = s->ev[0];
    memmove(s->ev, s->ev + 1, sizeof(BEvent) * (s->nev - 1)); s->nev--;
    BS st = get(s, e.pos);
    if (btype(st) == e.type) triggerEvent(s, n, st, e.pos, e.b0, e.b1);
  }
}
static void tickBlockEntities(St *s, int n) {
  s->tickingBE = 1;
  for (int i = 0; i < s->npend; i++) s->tickers[s->ntickers++] = s->pendingT[i];
  s->npend = 0;
  int cnt = s->ntickers, kept = 0;
  for (int i = 0; i < cnt; i++) {     /* tickers[] is not appended to while tickingBE */
    int w = s->tickers[i];
    int id = s->wr[w];
    if (id < 0) continue;
    if (s->bes[id].removed) continue;
    BE *be = &s->bes[id];
    if (!be->removed && be->hasLevel && TY(get(s, be->pos)) == T_MOVING) beTick(s, n, id);
    s->tickers[kept++] = w;
  }
  s->ntickers = kept;
  s->tickingBE = 0;
}
static void serverTick(St *s, int n) {
  s->handling = 1; s->gameTime++;
  blockTicksPhase(s, n);
  runBlockEvents(s, n);
  s->handling = 0;
  tickBlockEntities(s, n);
}

/* ------------------------------------------------------------------ pin-hole driver (BruteMain.lean) */
static int NF = 64;   /* engine fuel: 64 in umbrute, 100000 in umtest */
typedef struct { int series, k, newMask, lmax, tmax, y0, s1; } Cfg;

static void resetSt(St *s, int ox, int oy, int oz) {
  for (int i = 0; i < s->ntl; i++) { int c = s->tlist[i]; s->cell[c] = AIRCELL; s->touched[c] = 0; }
  s->ntl = 0; s->ox = ox; s->oy = oy; s->oz = oz;
  s->gameTime = 0; s->subTick = 0; s->nticks = 0; s->nev = 0; s->handling = 0;
  s->nbes = 0; s->nwr = 0; s->ntickers = 0; s->npend = 0; s->tickingBE = 0;
  s->nstack = 0; s->nadded = 0; s->upCount = 0;
}
static BS digitBS(int series, int d) {
  if (series == 0) {
    switch (d) { case 0: return OBS(D_DOWN, 0); case 1: return OBS(D_UP, 0); case 2: return NOTE(I_HARP, 0, 0);
                 case 3: return (BS)T_GLASS; case 4: return LAMP(0); default: return (BS)T_SAND; }
  }
  switch (d) { case 0: return OBS(D_DOWN, 0); case 1: return OBS(D_UP, 0); case 2: return PISTON(0, D_UP, 0);
               case 3: return AIR; case 4: return PISTON(0, D_DOWN, 0); case 5: return RSB; default: return NOTE(I_HARP, 0, 0); }
}

/* Repeat detection = BruteMain.simulate: exact snapshot equality of (non-air cells relative to the min corner, with the
   live BE's (progress, dir, extending); pending ticks in list order relative to the min corner and to gameTime).
   Cells are kept unsorted: an order-independent hash (like BruteMain.fastHash) is the pre-filter, and on a hash hit the
   two cell sets are compared exactly (positions are distinct, so set equality = equality of Lean's sorted lists). */
typedef struct { int32_t x, y, z; BS b; int32_t be; } SCell;   /* be = -1 or progress | dir<<4 | ext<<8 */
typedef struct { int32_t x, y, z, type; int64_t dt; } STk;
typedef struct { int nc, nt; P3 base; uint64_t h; int off, toff; } Snap;
#define POOL (1 << 22)
static SCell cpool[POOL]; static STk tpool[POOL / 4];
static int cuse, tuse;

static inline uint64_t mix64(uint64_t h, uint64_t v) { return (h ^ v) * 1099511628211ull; }
static int takeSnap(St *s, Snap *sn) {
  if (cuse + s->ntl > POOL || tuse + s->nticks > POOL / 4) return 0;
  SCell *c = cpool + cuse; int nc = 0;
  P3 base = {0, 0, 0};
  for (int i = 0; i < s->ntl; i++) {
    int ci = s->tlist[i];
    if (isAirB(s->cell[ci].bs)) continue;
    P3 q = toP3(s, ci);
    int id = s->cell[ci].be, bev = -1;
    if (id >= 0 && !s->bes[id].removed) bev = s->bes[id].progress | s->bes[id].dir << 4 | s->bes[id].extending << 8;
    SCell e = {q.x, q.y, q.z, s->cell[ci].bs, bev};
    if (!nc) base = q;
    else { if (q.x < base.x) base.x = q.x; if (q.y < base.y) base.y = q.y; if (q.z < base.z) base.z = q.z; }
    c[nc++] = e;
  }
  uint64_t h = 0;
  for (int i = 0; i < nc; i++) {
    c[i].x -= base.x; c[i].y -= base.y; c[i].z -= base.z;
    uint64_t v = mix64(14695981039346656037ull, (uint64_t)(c[i].x + 64 * c[i].y + 4096 * c[i].z));
    v = mix64(v, c[i].b); v = mix64(v, (uint64_t)(int64_t)c[i].be);
    h += v;
  }
  STk *t = tpool + tuse;
  for (int i = 0; i < s->nticks; i++) {
    P3 q = toP3(s, s->ticks[i].pos);
    STk e = {q.x - base.x, q.y - base.y, q.z - base.z, s->ticks[i].type, s->ticks[i].trigger - s->gameTime};
    t[i] = e;
    h = mix64(h, (uint64_t)(e.x + 64 * e.y + 4096 * e.z + 262144 * e.type));
    h = mix64(h, (uint64_t)e.dt);
  }
  sn->nc = nc; sn->nt = s->nticks; sn->base = base; sn->h = h; sn->off = cuse; sn->toff = tuse;
  return 1;
}
static int snapEq(Snap *a, Snap *o) {
  if (a->nc != o->nc || a->nt != o->nt || a->nc == 0) return 0;
  for (int j = 0; j < a->nt; j++) { STk *x = &tpool[o->toff + j], *y = &tpool[a->toff + j];
    if (x->x != y->x || x->y != y->y || x->z != y->z || x->type != y->type || x->dt != y->dt) return 0; }
  SCell *ca = cpool + a->off, *co = cpool + o->off;
  for (int i = 0; i < a->nc; i++) {
    int f = 0;
    for (int j = 0; j < o->nc && !f; j++)
      f = co[j].x == ca[i].x && co[j].y == ca[i].y && co[j].z == ca[i].z && co[j].b == ca[i].b && co[j].be == ca[i].be;
    if (!f) return 0;
  }
  return 1;
}

static St *ST;
/* returns the outcome byte; *gtOut = n */
static int simulate(Cfg *c, const int *d, int L, int *gtOut) {
  St *s = ST;
  static Snap hist[1024]; int nh = 0;
  cuse = tuse = 0;
  volatile int n = 1;
  int code = setjmp(s->jb);
  if (code) { *gtOut = n; return code; }
  resetSt(s, -BX / 2, c->y0 - BY / 2, -BZ / 2);
  P3 c0 = {0, c->y0, 0};
  Pos col = toIx(s, c0);
  writeCell(s, col, PISTON(0, D_UP, 0));
  writeCell(s, rel(col, D_UP, 1), PISTON(1, D_DOWN, 0));
  for (int i = 0; i < L; i++) { BS b = digitBS(c->series, d[i]); if (!isAirB(b)) writeCell(s, rel(col, D_UP, 2 + i), b); }
  Pos trig = rel(col, D_DOWN, 1);
  (void)cmut(s, trig);                     /* trig is a candidate cell from the start (`init`) */
  setBlock(s, NF, trig, RSB, 3, 512);      /* poke */
  serverTick(s, NF);
  setBlock(s, NF, trig, AIR, 3, 512);      /* poke air */
  for (int it = 0; it < c->tmax; it++) {
    if (s->nticks == 0 && s->nev == 0 && s->ntickers == 0 && s->npend == 0) { *gtOut = n; return n <= 239 ? n : 240; }
    if (s->nev == 0) {
      Snap a;
      if (!takeSnap(s, &a)) { *gtOut = n; return 254; }
      for (int i = 0; i < nh; i++) {
        if (hist[i].h != a.h || !snapEq(&a, &hist[i])) continue;
        *gtOut = n;
        return hist[i].base.x == a.base.x && hist[i].base.y == a.base.y && hist[i].base.z == a.base.z ? 251 : 250;
      }
      if (nh >= 1024) { *gtOut = n; return 254; }
      cuse += a.nc; tuse += a.nt; hist[nh++] = a;
    }
    serverTick(s, NF);
    n = n + 1;
  }
  *gtOut = n;
  return 252;
}

static int keepT(Cfg *c, const int *d, int L) {
  int hasNew = 0;
  for (int i = 0; i < L; i++) if ((c->newMask >> d[i]) & 1) hasNew = 1;
  if (!hasNew) return 0;
#define ISAIR(x) (c->series == 1 && (x) == 3)
#define ISPU(x) (c->series == 1 && (x) == 2)
#define ISPD(x) (c->series == 1 && (x) == 4)
  if (c->series == 0 && c->s1) {
    int d0 = L > 0 ? d[0] : 99, d1 = L > 1 ? d[1] : 99;
    int cond = d0 == 2 || d0 == 4 || d0 == 5;
    if (!(d0 == 1 || (cond && d1 == 1))) return 0;
  }
  if (ISAIR(d[L - 1])) return 0;
  int i0 = L;
  for (int i = 0; i < L; i++) if (i0 == L && ISAIR(d[i])) i0 = i;
  if (1 + i0 > 12) return 0;
  for (int i = 0; i < L; i++) if (ISAIR(d[i])) {
    int ok = (i >= 1 && ISPU(d[i - 1])) || (i + 1 < L && ISPD(d[i + 1]));
    if (!ok) return 0;
  }
  for (int i = 0; i < L; i++) if (!ISAIR(d[i])) {
    int ok = i + 2 <= 12;
    for (int j = 0; j < L; j++) {
      if (j < i && ISPU(d[j]) && i - j <= 12) ok = 1;
      if (j > i && ISPD(d[j]) && j - i <= 12) ok = 1;
    }
    if (!ok) return 0;
  }
  return 1;
}
static uint64_t ipow(uint64_t k, int e) { uint64_t r = 1; while (e--) r *= k; return r; }
static uint64_t PW[64];
static int unrank(Cfg *c, uint64_t idx, int *d) {
  if (!PW[0]) for (int l = 0; l < 40; l++) PW[l] = ipow(c->k, l);
  uint64_t rem = idx; int L = 1;
  while (rem >= PW[L]) { rem -= PW[L]; L++; }
  for (int i = 0; i < L; i++) { d[i] = (int)(rem % c->k); rem /= c->k; }
  return L;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }

/* ------------------------------------------------------------------ generic mode (= ai/lean/UM/TestMain.lean `umtest`)
   umflat T start.txt trigger.txt maxTicks : prints, for every run (manual, then one per observer unless `noauto`),
   `RUN label` then one JSON line per tick {"t","oos","blocks","log"} like umtest's trace.json (no phase markers, no sites). */
typedef struct { P3 p; BS b; } PB;
static int dirOf(const char *v) { for (int d = 0; d < 6; d++) if (!strcmp(v, DSTR[d])) return d; return -1; }
static int parseLine(char *l, PB *o) {
  char name[64], *tok, *save; int x = 0, y = 0, z = 0, k = 0;
  char kv[16][2][32]; int nkv = 0;
  for (tok = strtok_r(l, " \t\n", &save); tok; tok = strtok_r(0, " \t\n", &save), k++) {
    if (k == 0) x = atoi(tok); else if (k == 1) y = atoi(tok); else if (k == 2) z = atoi(tok);
    else if (k == 3) snprintf(name, sizeof name, "%s", tok);
    else { char *e = strchr(tok, '='); if (!e || nkv >= 16) continue; *e = 0;
           snprintf(kv[nkv][0], 32, "%s", tok); snprintf(kv[nkv][1], 32, "%s", e + 1); nkv++; }
  }
  if (k < 4) return 0;
#define G(key) ({ const char *r_ = 0; for (int i_ = 0; i_ < nkv; i_++) if (!strcmp(kv[i_][0], key)) r_ = kv[i_][1]; \
                  if (!r_) { fprintf(stderr, "missing %s for %s\n", key, name); exit(2); } r_; })
#define BB(key) (!strcmp(G(key), "1"))
#define DD() ({ int d_ = dirOf(G("facing")); if (d_ < 0) { fprintf(stderr, "bad facing\n"); exit(2); } d_; })
  P3 p = {x, y, z}; BS b;
  if (!strcmp(name, "air")) b = AIR;
  else if (!strcmp(name, "sandstone")) b = T_SAND;
  else if (!strcmp(name, "glass")) b = T_GLASS;
  else if (!strcmp(name, "redstone_block")) b = RSB;
  else if (!strcmp(name, "slime_block")) b = T_SLIME;
  else if (!strcmp(name, "honey_block")) b = T_HONEY;
  else if (!strcmp(name, "cyan_glazed_terracotta")) b = mk(T_TERRA, DD(), 0, 0, 0);
  else if (!strcmp(name, "observer")) b = OBS(DD(), BB("powered"));
  else if (!strcmp(name, "note_block")) {
    const char *in = G("instrument"); int i = -1;
    for (int j = 0; j < 4; j++) if (!strcmp(in, ISTR[j])) i = j;
    if (i < 0) { fprintf(stderr, "UNSUPPORTED instrument %s (prototype keeps harp/basedrum/hat/bass only)\n", in); exit(3); }
    b = NOTE(i, atoi(G("note")), BB("powered"));
  }
  else if (!strcmp(name, "redstone_lamp")) b = LAMP(BB("lit"));
  else if (!strcmp(name, "piston")) b = PISTON(BB("sticky"), DD(), BB("extended"));
  else if (!strcmp(name, "piston_head")) b = HEAD(BB("sticky"), DD(), BB("short"));
  else if (!strcmp(name, "iron_trapdoor")) b = TRAP(DD(), !strcmp(G("half"), "top"), BB("open"), BB("powered"));
  else { fprintf(stderr, "unsupported block %s\n", name); exit(2); }
  o->p = p; o->b = b;
  return 1;
}
static PB *readWorld(const char *f, int *n) {
  FILE *fp = fopen(f, "r"); if (!fp) { perror(f); exit(2); }
  PB *w = malloc(sizeof(PB) * 100000); *n = 0; char l[512];
  while (fgets(l, sizeof l, fp)) {
    char *q = l; while (*q == ' ' || *q == '\t') q++;
    if (*q == '\n' || *q == 0 || *q == '#') continue;
    PB e; if (parseLine(q, &e) && !isAirB(e.b)) w[(*n)++] = e;
  }
  fclose(fp); return w;
}
static void printTick(St *s, int t, const char *oos) {
  printf("{\"t\":%d,\"oos\":%s,\"blocks\":[", t, oos ? oos : "null");
  int first = 1; char b[96];
  for (int i = 0; i < s->ntl; i++) {
    int ci = s->tlist[i]; BS v = s->cell[ci].bs;
    if (isAirB(v)) continue;
    bsStr(v, b);
    printf("%s[%ld,%ld,%ld,\"%s\"]", first ? "" : ",", ci % BX + (long)s->ox, ci / (BX * BZ) + (long)s->oy,
           (ci / BX) % BZ + (long)s->oz, b);
    first = 0;
  }
  printf("],\"log\":[%s]}\n", LBn ? LB : "");
  LBn = 0; if (LB) LB[0] = 0;
}
static void genericRun(const char *label, PB *init, int ni, PB *trig, int nt, P3 *fires, int nf, P3 *bumps, int nb,
                       P3 *pulse, int np, int m) {
  St *s = ST;
  long mn[3] = {1L << 30, 1L << 30, 1L << 30}, mxv[3] = {-(1L << 30), -(1L << 30), -(1L << 30)};
  for (int i = 0; i < ni + nt; i++) { P3 p = i < ni ? init[i].p : trig[i - ni].p; long c[3] = {p.x, p.y, p.z};
    for (int a = 0; a < 3; a++) { if (c[a] < mn[a]) mn[a] = c[a]; if (c[a] > mxv[a]) mxv[a] = c[a]; } }
  if (ni + nt == 0) { mn[0] = mn[1] = mn[2] = mxv[0] = mxv[1] = mxv[2] = 0; }
  LOGON = 0; LBn = 0;
  printf("RUN %s\n", label);
  volatile int t = 0;
  int code = setjmp(s->jb);
  if (code) { LOGON = 0; printTick(s, t, code == 253 ? "\"abort-oos\"" : "\"abort-box\""); return; }
  resetSt(s, (mn[0] + mxv[0]) / 2 - BX / 2, (mn[1] + mxv[1]) / 2 - BY / 2, (mn[2] + mxv[2]) / 2 - BZ / 2);
  for (int i = 0; i < ni; i++) { Pos q = toIx(s, init[i].p); if (cget(s, q)->bs == AIR) writeCell(s, q, init[i].b); }  /* St.ofList: first wins */
  LOGON = 1;
  for (int i = 0; i < nt; i++) setBlock(s, NF, toIx(s, trig[i].p), trig[i].b, 3, 512);      /* poke */
  for (int i = 0; i < nf; i++) scheduleTick(s, toIx(s, fires[i]), T_OBS, 2);
  for (int i = 0; i < nb; i++) addAndRun(s, NF, uSimple(toIx(s, bumps[i]), T_AIR));           /* bump */
  printTick(s, 0, 0);
  for (; t < m;) {
    serverTick(s, NF);
    if (t == 0) { LOGON = 0; char *keep = LB ? strdup(LB) : 0; size_t kn = LBn;
      for (int i = 0; i < np; i++) setBlock(s, NF, toIx(s, pulse[i]), AIR, 3, 512);
      if (keep) { strcpy(LB, keep); free(keep); } LBn = kn; LOGON = 1; }
    t = t + 1;
    printTick(s, t, 0);
  }
}
static int genericMain(const char *sf, const char *tf, int m) {
  NF = 100000;
  int ni; PB *init = readWorld(sf, &ni);
  PB trig[256]; int nt = 0; P3 fires[256], bumps[256], pulse[256]; int nf = 0, nb = 0, np = 0, autoObs = 1;
  FILE *fp = fopen(tf, "r"); if (!fp) { perror(tf); return 2; }
  char l[512];
  while (fgets(l, sizeof l, fp)) {
    char *q = l; while (*q == ' ' || *q == '\t') q++;
    q[strcspn(q, "\r\n")] = 0;
    if (!*q || *q == '#') continue;
    P3 p;
    if (!strncmp(q, "poke ", 5)) { if (!parseLine(q + 5, &trig[nt])) return 2; nt++; }
    else if (sscanf(q, "pulse %d %d %d", &p.x, &p.y, &p.z) == 3) { PB e = {p, RSB}; trig[nt++] = e; pulse[np++] = p; }
    else if (!strcmp(q, "noauto")) autoObs = 0;
    else if (sscanf(q, "fire %d %d %d", &p.x, &p.y, &p.z) == 3) fires[nf++] = p;
    else if (sscanf(q, "update %d %d %d", &p.x, &p.y, &p.z) == 3) bumps[nb++] = p;
    else { fprintf(stderr, "ERROR bad trigger %s\n", q); return 2; }
  }
  fclose(fp);
  int nobs = 0; for (int i = 0; i < ni; i++) if (autoObs && TY(init[i].b) == T_OBS) nobs++;
  double t0 = now();
  if (nt || nf || nb || !nobs) genericRun("manual", init, ni, trig, nt, fires, nf, bumps, nb, pulse, np, m);
  for (int i = 0; i < ni && autoObs; i++) if (TY(init[i].b) == T_OBS) {
    char lab[96]; sprintf(lab, "observer %d %d %d", init[i].p.x, init[i].p.y, init[i].p.z);
    genericRun(lab, init, ni, 0, 0, &init[i].p, 1, 0, 0, 0, 0, m);
  }
  fprintf(stderr, "umflat generic: %.3f s\n", now() - t0);
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 5 && !strcmp(argv[1], "T")) {
    ST = calloc(1, sizeof(St));
    for (long i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;
    return genericMain(argv[2], argv[3], atoi(argv[4]));
  }
  if (argc != 11) { fprintf(stderr, "usage: umflat series k newmask lmax tmax y0 s1 (J lo hi | B seed n)\n"); return 2; }
  Cfg c = {atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]), atoi(argv[7])};
  ST = calloc(1, sizeof(St));
  for (int i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;
  uint64_t a = strtoull(argv[9], 0, 10), b = strtoull(argv[10], 0, 10);
  int d[64]; long nsim = 0, ngt = 0; double t0 = now();
  if (argv[8][0] == 'J') {
    uint8_t *out = malloc(b - a);
    for (uint64_t idx = a; idx < b; idx++) {
      int L = unrank(&c, idx, d), gt;
      if (!keepT(&c, d, L)) { out[idx - a] = 255; continue; }
      out[idx - a] = (uint8_t)simulate(&c, d, L, &gt); nsim++; ngt += gt;
    }
    fwrite(out, 1, b - a, stdout);
  } else {
    uint64_t tot = 0; for (int l = 1; l <= c.lmax; l++) tot += ipow(c.k, l);
    uint64_t x = a + 88172645463325252ull; long acc = 0;
    while (nsim < (long)b) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      int L = unrank(&c, x % tot, d), gt;
      if (!keepT(&c, d, L)) continue;
      acc += simulate(&c, d, L, &gt); nsim++; ngt += gt;
    }
    if (acc == 42) puts("");
  }
  double t1 = now();
  fprintf(stderr, "umflat: %ld sims, %ld gt, %.3f s, %.1f us/sim, %.3f us/gt\n", nsim, ngt, t1 - t0,
          1e6 * (t1 - t0) / (nsim ? nsim : 1), 1e6 * (t1 - t0) / (ngt ? ngt : 1));
  return 0;
}
