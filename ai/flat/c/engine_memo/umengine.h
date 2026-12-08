/* umengine.h: THE ENGINE. Line-by-line C transcription of the Lean model (ai/lean/UM/{Basic,Block,State,Resolver,
   HashOrder,Engine,Tick}.lean): block states, flat state St, resolver, hash order, fuelled engine, serverTick.
   UNTRUSTED speed prototype (umbrute / umtest stay the ground truth, see ../README.md LIMITATIONS).

   The body below the marker line is a VERBATIM copy of lines 20-908 of the locked ../umflat.c (the validated
   build); check_split.sh fails if they differ. Optimise here, then re-validate (pinhole runs + check_cases.py).
   Problem-independent: no driver, no outcome logic (that is umrun.h), no enumeration (that is drv_*.c).
   Box size: -DBX/-DBY/-DBZ (default 16 x 256 x 16 = pin-hole column), margin MG = 6 cells, capacities MAX*.

   Extra code 254 (not in Lean): the fixed box/arrays overflowed. Any setOos -> longjmp(s->jb, 253). */
#ifndef UMENGINE_H
#define UMENGINE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <setjmp.h>
#include <time.h>
/* ===== verbatim umflat.c 20-908 ===== */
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
  uint32_t rd;                 /* MEMO COPY: bit i set = the cell that held block i at the start was read or written (engine_memo only) */
  uint32_t bitOf[NCELL];       /* MEMO COPY: 1 << i at the start cell of block i, else 0 */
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
#ifndef UM_ACCESS   /* MEMO COPY: access hook of cget / cmut; default = record the accessed start cells (a driver may define its own before including this file) */
#define UM_ACCESS(s, p) ((s)->rd |= (s)->bitOf[(p)])
#endif
static inline const Cell *cget(St *s, Pos p) { UM_ACCESS(s, p); return &s->cell[p]; }
static inline Cell *cmut(St *s, Pos p) {
  int i = p; UM_ACCESS(s, i);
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
#endif
