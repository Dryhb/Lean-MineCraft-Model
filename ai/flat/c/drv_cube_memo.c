/* drv_cube.c: CUBE problem driver (geometry kind "cube", ai/testing/bruteforce/cube.py) on engine/umengine.h + engine/umrun.h.
   A state = N blocks in the cells of a SIZE^3 cube (any cells, not necessarily connected), each one of the K non-air codes of the
   SPEC file, + the cell t (0..N-1, ascending cell order) that receives ONE block update (must be a piston, else byte 255).
     idx = ((placement * K^N) + labelling) * N + t
     placement = combinatorial rank of the ascending cell numbers c_0 < .. < c_{N-1} (c = x + SIZE*y + SIZE^2*z): sum C(c_i, i+1)
     labelling = sum code_i * K^i (code_i = digit of the i-th cell)
   Start: the cube centred in the world box [wo, wo + ws), blocks placed silently (writeCell), pistons retracted, then
   serverTick + the run layer's outcome loop (as drv_shapes.c). A non-air cell outside the world box -> 249, 254 = C overflow.
   Native prunes ([H], byte 255; the problem's [prunes]):
     interaction_range : every block has another block within Manhattan distance MAXD (= 4: <= 3 air cells between)
     two_ns_pistons    : >= 2 pistons facing north or south (flying north / south; symmetry gives the other direction)
     power_source      : >= 1 observer or redstone block
     piston_reach      : some piston within reach of some source: redstone block Manhattan <= 2, observer <= 3
                         (direct, through a conductor, or by quasi-connectivity: a superset of the powering geometry)
     translation       : the placement's bounding box touches the x = 0, y = 0 and z = 0 faces of the cube (one representative per
                         translation class; the start is centred by BOUNDING BOX in the world box, like drv_shapes.c). Needs the engine to be
                         translation invariant (HashMap order!): mode T checks it.
     updated_powered   : the updated piston is powered at the start, else the update does nothing (checkIfExtend: no signal and not extended)
                         and the state is dead after 1 gt (byte 1: mode V checks it). `powered` = the engine's pistonSignal on the cube-local
                         cells (signalB / conductor / directSignalB of umengine.h). Only a redstone block can power a piston at the start
                         (observers start unpowered), so this also requires >= 1 redstone block.
     ns_front          : the >= 2 N/S pistons must each have a block directly in front (north piston: cell north of it; south piston: cell south)
     pull_support      : a state with a counted north-facing AND a counted south-facing piston (one of them can only pull, whichever way it flies) needs
                         >= 1 sticky piston or slime block. Symmetric under the north-south mirror, as the mirror cut requires
     source_useful     : EVERY redstone block / observer is within reach of some piston (rsb <= 2, observer <= 3 Manhattan); implies piston_reach
     tc_needs_support  : glazed terracotta only if the state has a slime block or a sticky piston (else it behaves like any other block: it only
                         matters when pulled/pushed by slime or sticky; user rule 2026-12-08)
     obs_needed        : trapdoor, redstone lamp or glass only if the state has an observer (user rule 2026-12-08)
     slime_adjacent    : every slime block has a face-adjacent block
     plain_attached    : every plain block (sandstone, glass, lamp, terracotta, trapdoor) has a face-adjacent active block (piston, slime, observer, redstone block)
     trapdoor_observed : every trapdoor lies in the facing cell of some observer (else it acts like glass: no block updates for a buded piston) (user 2026-12-08)
     mirror            : one representative per orbit under the east-west, north-south and both mirrors (placement mirrored inside its bbox, facings
                         swapped in the codes; terracotta / trapdoor unchanged). Needs the engine to be mirror invariant (update order!): modes M, Z check it.
   Labellings are enumerated by a depth-first search over the cells with feasibility cuts (>= 2 N/S pistons, >= 1 redstone block still
   reachable with the cells left), not one by one: whole subtrees of the labelling index are skipped.
   SPEC file: first line K, then K lines: the packed BS (uint32, umengine.h `mk`) of each code, in alphabet order (no air).
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N J lo hi  -> one outcome byte per raw index on stdout (binary)
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N Q lo hi  -> same as J but sparse: uint32 count, count x uint32 offset (index - lo), count x outcome byte (rest = 255; range < 2^32)
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N B seed n -> time n random unpruned attempts (stderr)
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N V seed n -> check updated_powered: n random states passing the other prunes, simulated;
                                                                  "V tested unpowered violations(unpowered but simulation != 1) powered_dead(info)"
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N T seed n -> check translation: n random states passing all prunes, simulated at the
                                                                  canonical position and at a random other one; "T tested mismatches"
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N M seed n -> check mirror: n random states passing the prunes, simulated and their east-west mirror image;
                                                                  "M tested mismatches (outcome byte differs) class_mismatches (dead-in-1 / flying / other differs)"
     umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N S idx    -> the start state + trigger of idx as umtest lines (check) */
#include <math.h>
#ifdef LAZYSEARCH   /* build umcube_lazy: trace-guided search (modes L, K). cget / cmut call lzUnknown for a cell whose start content is not decided yet (bitOf = 0) */
static void lzUnknown(void *s, int p);
#define UM_ACCESS(s, p) do { if (!(s)->bitOf[(p)]) lzUnknown((s), (p)); } while (0)
#endif
#include "engine_memo/umrun.h"   /* MEMO COPY of the engine: cget / cmut record the accessed start cells (St.rd) */
#define OUT_OF_WORLD 249
#define WMAX (BX - 2 * MG - 2)
#define MAXN 12
#define MAXD 4
static int K, SZ, N, TMAX; static BS CODE[64]; static P3 WO, WS; static St *ST;
static uint64_t BINO[260][MAXN + 1], KP[MAXN + 2], PB, NLAB, NPL;   /* binomials, K^i, indices per placement, labellings, placements */

static void binom(int nc) {
  for (int n = 0; n <= nc; n++) { BINO[n][0] = 1; for (int k = 1; k <= MAXN; k++) BINO[n][k] = n == 0 ? 0 : BINO[n - 1][k - 1] + BINO[n - 1][k]; }
}
static void unrankPl(uint64_t r, int *c) {
  int n = SZ * SZ * SZ;
  for (int i = N; i >= 1; i--) { int x = n - 1; while (BINO[x][i] > r) x--; r -= BINO[x][i]; c[i - 1] = x; n = x; }
}
static P3 CELLTAB[256];   /* cell number -> (x, y, z), filled once in main (no divisions in the hot loops) */
static inline P3 cellP(int c) { return CELLTAB[c]; }
static inline int dist(int a, int b) { P3 p = cellP(a), q = cellP(b); return abs(p.x - q.x) + abs(p.y - q.y) + abs(p.z - q.z); }
static int isPiston(BS b) { return TY(b) == T_PISTON; }
static int placementOk(const int *c) {   /* interaction_range */
  for (int i = 0; i < N; i++) { int ok = 0; for (int j = 0; j < N && !ok; j++) ok = j != i && dist(c[i], c[j]) <= MAXD; if (!ok) return 0; }
  return 1;
}
static int MIN3[3], EXT3[3];
static int placementCanon(const int *c) {   /* translation: bbox touches x = 0, y = 0, z = 0; also sets MIN3 / EXT3 */
  int mn[3] = {99, 99, 99}, mx[3] = {-1, -1, -1};
  for (int i = 0; i < N; i++) { P3 p = cellP(c[i]); int v[3] = {p.x, p.y, p.z}; for (int a = 0; a < 3; a++) { if (v[a] < mn[a]) mn[a] = v[a]; if (v[a] > mx[a]) mx[a] = v[a]; } }
  for (int a = 0; a < 3; a++) { MIN3[a] = mn[a]; EXT3[a] = mx[a] - mn[a] + 1; }
  return mn[0] == 0 && mn[1] == 0 && mn[2] == 0;
}
static int GRID[216]; static uint32_t NEAR3[MAXN];   /* per placement: block index + 1 per cube cell (0 = air); cells within Manhattan 3 of each block */
static uint8_t OCCB[256]; static int OCCN[MAXN][2], NBI[MAXN][6], IDXC[256], LOCL[MAXN][MAXN], NLOC[MAXN], SRCL[MAXN][MAXN], NSRC[MAXN], CAN[MAXN + 1];   /* per placement: cell occupied; for cell i: block directly north / south of it */
static void placementPrep(const int *c) {
  memset(OCCB, 0, sizeof OCCB); for (int i = 0; i < N; i++) { OCCB[c[i]] = 1; IDXC[c[i]] = i; }
  memset(GRID, 0, sizeof(int) * SZ * SZ * SZ); for (int i = 0; i < N; i++) GRID[c[i]] = i + 1;   /* cell number = x + SZ*y + SZ^2*z */
  for (int i = 0; i < N; i++) { NEAR3[i] = 0; for (int j = 0; j < N; j++) if (j != i && dist(c[i], c[j]) <= 3) NEAR3[i] |= 1u << j; }
  for (int i = 0; i < N; i++) { P3 p = cellP(c[i]); const int st[6] = {SZ, SZ, SZ * SZ, SZ * SZ, 1, 1};   /* neighbour block index (or -1) per D_DOWN D_UP D_NORTH D_SOUTH D_WEST D_EAST */
    int lo[6] = {p.y > 0, p.y < SZ - 1, p.z > 0, p.z < SZ - 1, p.x > 0, p.x < SZ - 1};
    for (int d = 0; d < 6; d++) { int q = c[i] + (d & 1 ? st[d] : -st[d]); NBI[i][d] = lo[d] && OCCB[q] ? IDXC[q] : -1; } }
  for (int i = 0; i < N; i++) { P3 p = cellP(c[i]); OCCN[i][0] = p.z > 0 && OCCB[c[i] - SZ * SZ]; OCCN[i][1] = p.z < SZ - 1 && OCCB[c[i] + SZ * SZ]; }
  /* branch cuts (exact: same results as checking everything at the leaf): cells are assigned from index N-1 down to 0, so a rule about cell j is
     decidable as soon as the smallest index among the cells it reads is assigned. LOC: neighbour rules (slime_adjacent, plain_attached,
     trapdoor_observed), SRCL: source_useful (a piston within Manhattan 3). CAN[i]: cells 0..i-1 that can still host a counted N/S piston. */
  for (int m = 0; m < N; m++) NLOC[m] = NSRC[m] = 0;
  for (int j = 0; j < N; j++) {
    int fl = j, fs = j; for (int e = 0; e < 6; e++) if (NBI[j][e] >= 0 && NBI[j][e] < fl) fl = NBI[j][e];
    for (int k = 0; k < N; k++) if (dist(c[j], c[k]) <= 3 && k < fs) fs = k;
    LOCL[fl][NLOC[fl]++] = j; SRCL[fs][NSRC[fs]++] = j;
  }
  CAN[0] = 0; for (int i = 0; i < N; i++) CAN[i + 1] = CAN[i] + (OCCN[i][0] || OCCN[i][1]);
}
static int ISN[64], ISS[64], ISSUP[64], MIRC[64], ISOBS[64], ISTC[64], ISTRLAGL[64], ISPLAIN[64], ISACT[64], ISSL[64], ISTRAP[64];   /* code: north / south piston, sticky piston or slime, mirror code (east <-> west) */
static int labelOkG(const int *d);   /* the count rules only (what the DFS cannot check before the last digit) */
static int labelOk(const int *c, const int *d) {
  /* two_ns_pistons + ns_front (only pistons facing N/S with a block directly in front count) + pull_support (a counted south piston
     needs a sticky piston or slime block somewhere) + power_source + piston_reach / source_useful (every source within reach of a piston) */
  int ns = 0, src = 0, pull = 0, pullN = 0, sup = 0, obs = 0, tc = 0, trlagl = 0;
  for (int i = 0; i < N; i++) { int k = d[i]; BS b = CODE[k];
    if (ISN[k] && OCCN[i][0]) { ns++; pullN = 1; }
    if (ISS[k] && OCCN[i][1]) { ns++; pull = 1; }
    sup |= ISSUP[k]; obs |= ISOBS[k]; tc |= ISTC[k]; trlagl |= ISTRLAGL[k]; if (TY(b) == T_RSB || TY(b) == T_OBS) src = 1; }
  if (ns < 2 || !src || (pull && pullN && !sup)) return 0;   /* pull_support: symmetric under the north-south mirror */
  if ((tc && !sup) || (trlagl && !obs)) return 0;   /* tc_needs_support, obs_needed */
  for (int i = 0; i < N; i++) {   /* slime_adjacent, plain_attached, trapdoor_observed */
    int k = d[i], has = 0, act = 0;
    if (!ISSL[k] && !ISPLAIN[k]) continue;
    for (int e = 0; e < 6; e++) { int j = NBI[i][e]; if (j >= 0) { has = 1; act |= ISACT[d[j]]; } }
    if (ISSL[k] ? !has : !act) return 0;
    if (ISTRAP[k]) { int ok = 0; for (int j = 0; j < N && !ok; j++) ok = ISOBS[d[j]] && NBI[j][FA(CODE[d[j]])] == i; if (!ok) return 0; }
  }
  for (int j = 0; j < N; j++) { int t = TY(CODE[d[j]]); if (t != T_RSB && t != T_OBS) continue;   /* source_useful */
    int ok = 0; for (int i = 0; i < N && !ok; i++) ok = isPiston(CODE[d[i]]) && dist(c[i], c[j]) <= (t == T_RSB ? 2 : 3);
    if (!ok) return 0; }
  return 1;
}
static int labelOkG(const int *d) {   /* = the first half of labelOk: two_ns_pistons, ns_front, pull_support, power_source, tc_needs_support, obs_needed */
  int ns = 0, src = 0, pull = 0, pullN = 0, sup = 0, obs = 0, tc = 0, trlagl = 0;
  for (int i = 0; i < N; i++) { int k = d[i]; BS b = CODE[k];
    if (ISN[k] && OCCN[i][0]) { ns++; pullN = 1; }
    if (ISS[k] && OCCN[i][1]) { ns++; pull = 1; }
    sup |= ISSUP[k]; obs |= ISOBS[k]; tc |= ISTC[k]; trlagl |= ISTRLAGL[k]; if (TY(b) == T_RSB || TY(b) == T_OBS) src = 1; }
  if (ns < 2 || !src || (pull && pullN && !sup)) return 0;
  if ((tc && !sup) || (trlagl && !obs)) return 0;
  return 1;
}
static int locOk(const int *d, int i) {   /* slime_adjacent, plain_attached, trapdoor_observed for cell i (all its neighbours assigned) */
  int k = d[i], has = 0, act = 0;
  if (!ISSL[k] && !ISPLAIN[k]) return 1;
  for (int e = 0; e < 6; e++) { int j = NBI[i][e]; if (j >= 0) { has = 1; act |= ISACT[d[j]]; } }
  if (ISSL[k] ? !has : !act) return 0;
  if (ISTRAP[k]) { int ok = 0; for (int e = 0; e < 6 && !ok; e++) { int j = NBI[i][e]; ok = j >= 0 && ISOBS[d[j]] && NBI[j][FA(CODE[d[j]])] == i; } if (!ok) return 0; }
  return 1;
}
static int srcOk(const int *c, const int *d, int j) {   /* source_useful for cell j (all cells within Manhattan 3 assigned) */
  int t = TY(CODE[d[j]]); if (t != T_RSB && t != T_OBS) return 1;
  for (int i = 0; i < N; i++) if (isPiston(CODE[d[i]]) && dist(c[i], c[j]) <= (t == T_RSB ? 2 : 3)) return 1;
  return 0;
}
/* Mirror group {id, X (east <-> west), Z (north <-> south), XZ}: placements mirrored inside their bounding box (coordinate -> EXT-1-coordinate; the bbox
   min stays 0), codes with the two facings swapped (terracotta / trapdoor are kept as they are: their orientation does not matter, user). One
   representative per orbit of (placement, labelling): the placement is the smallest of its images (mirrorCmp < 0: skip, the smaller image is enumerated),
   and when an image equals the placement (a stabiliser g) the labelling must be <= its image under g (mirrorKeep). Needs the engine to be invariant
   under both mirrors (update order!): modes M (east-west) and Z (north-south) check it. */
static int MGI[3][MAXN], MJG[3][MAXN], STAB[3], NSTAB, MIRZ[64], MIRXZ[64]; static const int *MCODE[3] = {MIRC, MIRZ, MIRXZ};
static void mirrorImages(const int *c) {
  for (int g = 0; g < 3; g++) for (int i = 0; i < N; i++) { P3 p = cellP(c[i]); int x = g != 1 ? EXT3[0] - 1 - p.x : p.x, z = g != 0 ? EXT3[2] - 1 - p.z : p.z; MGI[g][i] = x + SZ * p.y + SZ * SZ * z; }
}
static int mirrorCmp(const int *c) {
  mirrorImages(c); NSTAB = 0;
  for (int g = 0; g < 3; g++) {
    int m[MAXN]; for (int i = 0; i < N; i++) m[i] = MGI[g][i];
    for (int i = 1; i < N; i++) for (int j = i; j > 0 && m[j - 1] > m[j]; j--) { int t = m[j]; m[j] = m[j - 1]; m[j - 1] = t; }
    int r = 0; for (int i = N - 1; i >= 0 && !r; i--) r = m[i] < c[i] ? -1 : m[i] > c[i] ? 1 : 0;
    if (r < 0) return -1;
    if (!r) { for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (c[j] == MGI[g][i]) MJG[g][i] = j; STAB[NSTAB++] = g; }   /* cell i maps onto cell MJG[g][i] */
  }
  return NSTAB ? 0 : 1;
}
static int mirrorKeep(const int *d) {   /* symmetric placement: the labelling must be <= its image under every stabiliser (lexicographic, cell 0 first) */
  for (int s = 0; s < NSTAB; s++) {
    int g = STAB[s], e[MAXN]; for (int i = 0; i < N; i++) e[MJG[g][i]] = MCODE[g][d[i]];
    for (int i = 0; i < N; i++) if (d[i] != e[i]) { if (d[i] > e[i]) return 0; break; }
  }
  return 1;
}
static void digits(uint64_t lab, int *d) { for (int i = 0; i < N; i++) { d[i] = (int)(lab % K); lab /= K; } }
/* ---- exact 1-gt-dead shortcut: is piston t powered at the start? (cube-local cells CP / CB, N of them; everything else is air) */
static P3 CP[MAXN]; static BS CB[MAXN];
static const int DV[6][3] = {{0, -1, 0}, {0, 1, 0}, {0, 0, -1}, {0, 0, 1}, {-1, 0, 0}, {1, 0, 0}};   /* D_DOWN D_UP D_NORTH D_SOUTH D_WEST D_EAST */
static inline P3 relL(P3 p, int d) { P3 q = {p.x + DV[d][0], p.y + DV[d][1], p.z + DV[d][2]}; return q; }
static inline BS getL(P3 p) {
  if ((unsigned)p.x >= (unsigned)SZ || (unsigned)p.y >= (unsigned)SZ || (unsigned)p.z >= (unsigned)SZ) return AIR;   /* only the cube holds blocks */
  int i = GRID[p.x + SZ * (p.y + SZ * p.z)]; return i ? CB[i - 1] : AIR;
}
static int signalAtL(P3 p, int d) {
  BS st = getL(p); int a = signalB(st, d);
  if (conductor(st)) { int b = 0; for (int e = 0; e < 6; e++) { int v = directSignalB(getL(relL(p, e)), e); if (v > b) b = v; } return a > b ? a : b; }
  return a;
}
static int poweredL(P3 p, int f) {   /* = umengine.h pistonSignal */
  for (int d = 0; d < 6; d++) if (d != f && signalAtL(relL(p, d), d) > 0) return 1;
  if (signalAtL(p, D_DOWN) > 0) return 1;
  P3 u = relL(p, D_UP);
  for (int d = 0; d < 6; d++) if (d != D_DOWN && signalAtL(relL(u, d), d) > 0) return 1;
  return 0;
}
static void setCells(const int *c, const int *d) { for (int i = 0; i < N; i++) { CP[i] = cellP(c[i]); CB[i] = CODE[d[i]]; } }
static int SHIFT[3];   /* test T only: extra translation of the whole placement */
static P3 worldP(int c) {   /* bounding box (MIN3 / EXT3, set by placementCanon) centred in the world box */
  P3 p = cellP(c); P3 q = {p.x - MIN3[0] + WO.x + (WS.x - EXT3[0]) / 2 + SHIFT[0], p.y - MIN3[1] + WO.y + (WS.y - EXT3[1]) / 2 + SHIFT[1], p.z - MIN3[2] + WO.z + (WS.z - EXT3[2]) / 2 + SHIFT[2]};
  return q;
}

static int outOfWorld(St *s, int gt, void *ctx) {
  (void)gt; (void)ctx;
  for (int i = 0; i < s->ntl; i++) {
    int ci = s->tlist[i]; if (isAirB(s->cell[ci].bs)) continue;
    P3 q = toP3(s, ci);
    if (q.x < WO.x || q.x >= WO.x + WS.x || q.y < WO.y || q.y >= WO.y + WS.y || q.z < WO.z || q.z >= WO.z + WS.z) return OUT_OF_WORLD;
  }
  return 0;
}
static int TRACE;   /* mode W: print the non-air cells after every tick */
static int traceHook(St *s, int gt, void *ctx) {
  (void)ctx; if (!TRACE) return 0;
  printf("gt %d:", gt);
  for (int i = 0; i < s->ntl; i++) { int ci = s->tlist[i]; if (isAirB(s->cell[ci].bs)) continue; P3 q = toP3(s, ci); char b[96]; bsStr(s->cell[ci].bs, b); printf(" [%d %d %d %s]", q.x - WO.x - (WS.x - 4) / 2, q.y - WO.y - (WS.y - 4) / 2, q.z - WO.z - (WS.z - 4) / 2, b); }
  printf("\n"); return 0;
}
static int BITIX[MAXN]; static volatile int NBIT; static uint32_t LASTRD;   /* LASTRD: bit i = start cell of block i accessed by the last simulate */
static void clearBits(St *s) { for (int j = 0; j < NBIT; j++) s->bitOf[BITIX[j]] = 0; NBIT = 0; }
static int simulate(const int *c, const int *d, int t, int *gtOut) {
  St *s = ST; volatile int n = 1;
  int code = setjmp(s->jb);
  if (code) { *gtOut = n; LASTRD = s->rd; clearBits(s); return code; }
  um_reset(s, WO.x - MG - 1, WO.y - MG - 1, WO.z - MG - 1);
  for (int i = 0; i < N; i++) { int ix = toIx(s, worldP(c[i])); BITIX[i] = ix; s->bitOf[ix] = 1u << i; NBIT = i + 1; writeCell(s, ix, CODE[d[i]]); }   /* silent placement */
  s->rd = 0;
  addAndRun(s, NF, uSimple(toIx(s, worldP(c[t])), T_AIR));                       /* update (umtest `update`) */
  serverTick(s, NF);
  int r = outOfWorld(s, n, 0) ? OUT_OF_WORLD : um_classify(s, TMAX, &n, TRACE ? traceHook : outOfWorld, 0);
  *gtOut = n; LASTRD = s->rd; clearBits(s); return r;
}
static void readSpec(const char *f) {
  FILE *fp = fopen(f, "r"); if (!fp) { perror(f); exit(2); }
  if (fscanf(fp, "%d", &K) != 1 || K < 1 || K > 63) { fprintf(stderr, "bad spec\n"); exit(2); }
  for (int i = 0; i < K; i++) { unsigned v; if (fscanf(fp, "%u", &v) != 1) { fprintf(stderr, "bad spec\n"); exit(2); } CODE[i] = v; }
  fclose(fp);
}

/* ---- J mode: depth-first labelling search of one placement over the index range [lo, hi) */
static uint8_t *OUT; static uint64_t OA, LO, HI, PLB; static int CC[MAXN], DD[MAXN], ISRSB[64], SYMP; static long NSIM, NGT; static int RM; static int QM; static uint32_t *QO; static uint8_t *QV; static long QN, QCAP;   /* QM: sparse output (mode Q) */
/* ---- exact memo (this file = drv_cube.c + engine_memo): a simulation is a deterministic function of the start cells it ACCESSES (the engine
   copy records them in St.rd: bit i = the start cell of block i was read or written). Two states of the SAME placement with the same updated
   piston t and the same codes on the accessed blocks therefore run the same trace: never-accessed blocks cannot change anything (they are
   non-air in both states and never touched). So the outcome of a finished dead simulation (byte < 240) is cached under (t, accessed mask,
   codes of the accessed blocks); a later leaf of the same placement and t that agrees on a stored mask gets the byte without a simulation.
   Only dead results are stored (flying / loop / undecided / out-of-world / overflow are always simulated). Cache = per t a hash table
   (generation-stamped, cleared per placement) + a most-recently-hit list of masks. Exact w.r.t. the engine; modes: Q/J use it, P = Q without
   the memo, Y = Q with the memo AND a re-simulation of every hit (counts violations). [H] only as far as "St.rd records every access". */
#define MEMO_ML 16
#define MCAP (1u << 15)
typedef struct { uint64_t key; uint32_t gen; uint16_t mask; uint8_t val; } ME;
static ME *MT[MAXN]; static uint32_t MGT[MAXN], MCNT[MAXN]; static uint16_t MML[MAXN][MEMO_ML]; static int MNM[MAXN];   /* MGT: generation of table t (an entry is live iff its gen == MGT[t]) */
static int MEMO = 1, MVERIFY; static long NHIT, NREAL, NVIOL;
static inline uint64_t memoKey(uint32_t mask) { uint64_t k = 0; for (uint32_t m = mask; m; m &= m - 1) { int i = __builtin_ctz(m); k += (uint64_t)DD[i] * KP[i]; } return k; }
static inline uint32_t memoH(uint64_t key, uint32_t mask) { return (uint32_t)(((key + 0x9E3779B97F4A7C15ull * (mask + 1)) * 0xD6E8FEB86659FD93ull) >> 40) & (MCAP - 1); }
static inline void memoClearT(int t) { MGT[t]++; MCNT[t] = 0; MNM[t] = 0; }
static void memoNewPlacement(void) { for (int t = 0; t < N; t++) if (MCNT[t] || MNM[t]) memoClearT(t); }
static int memoGet(int t) {   /* cached byte of the current labelling for updated block t, or -1 */
  for (int q = 0; q < MNM[t]; q++) {
    uint32_t mask = MML[t][q]; uint64_t key = memoKey(mask);
    for (uint32_t h = memoH(key, mask);; h = (h + 1) & (MCAP - 1)) {
      ME *e = &MT[t][h]; if (e->gen != MGT[t]) break;
      if (e->key == key && e->mask == mask) { if (q) { uint16_t m0 = MML[t][q]; memmove(&MML[t][1], &MML[t][0], q * sizeof(uint16_t)); MML[t][0] = m0; } return e->val; }
    }
  }
  return -1;
}
static void memoPut(int t, uint32_t mask, uint8_t val) {
  if (mask == (1u << N) - 1) return;   /* every block accessed: no other labelling of this placement can match */
  if (!MT[t]) { MT[t] = calloc(MCAP, sizeof(ME)); MGT[t] = 1; }
  if (MCNT[t] * 2 >= MCAP) memoClearT(t);
  uint64_t key = memoKey(mask); int known = 0;
  for (int q = 0; q < MNM[t]; q++) if (MML[t][q] == mask) known = 1;
  if (!known) { int n = MNM[t] < MEMO_ML ? MNM[t]++ : MEMO_ML - 1; memmove(&MML[t][1], &MML[t][0], n * sizeof(uint16_t)); MML[t][0] = (uint16_t)mask; }
  uint32_t h = memoH(key, mask);
  while (MT[t][h].gen == MGT[t]) { if (MT[t][h].key == key && MT[t][h].mask == mask) return; h = (h + 1) & (MCAP - 1); }
  ME e = {key, MGT[t], (uint16_t)mask, val}; MT[t][h] = e; MCNT[t]++;
}
static void leaf(uint64_t lab) {
  for (int i = 0; i < N; i++) CB[i] = CODE[DD[i]];
  if (MVERIFY) { int full = labelOk(CC, DD), g = labelOkG(DD); if (full != g) { NVIOL++; if (NVIOL <= 5) fprintf(stderr, "LEAF VIOLATION lab %llu: labelOk %d, count rules only %d\n", (unsigned long long)lab, full, g); } }
  if (!labelOkG(DD) || (SYMP && !mirrorKeep(DD))) return;   /* the local rules (slime_adjacent, plain_attached, trapdoor_observed, source_useful) were checked on the way down (locOk / srcOk lists; mode Y re-checks them here) */
  uint32_t rsbm = 0; for (int i = 0; i < N; i++) rsbm |= (uint32_t)(TY(CB[i]) == T_RSB) << i;
  for (int t = 0; t < N; t++) {
    uint64_t idx = PLB + lab * N + t; if (idx < LO || idx >= HI) continue;
    if (!isPiston(CB[t]) || !(rsbm & NEAR3[t]) || !poweredL(CP[t], (int)FA(CB[t]))) continue;   /* updated_powered: only a redstone block can power at the start, and only within Manhattan 3 */   /* updated_powered */
    int gt = 0, hit = -1; uint8_t r;
    if (MEMO && MT[t]) hit = memoGet(t);
    if (hit >= 0 && !MVERIFY) { r = (uint8_t)hit; NHIT++; }
    else {
      r = (uint8_t)simulate(CC, DD, t, &gt); NREAL++; NGT += gt;
      if (hit >= 0) { NHIT++; if (r != hit) { NVIOL++; if (NVIOL <= 5) fprintf(stderr, "MEMO VIOLATION idx %llu: cached %d, simulated %d\n", (unsigned long long)idx, hit, r); } }
      else if (MEMO && r < 240) memoPut(t, LASTRD, r);
    }
    NSIM++;
    if (RM) printf("%llu %d %d %u\n", (unsigned long long)idx, r, gt, LASTRD);   /* mode R: research output, no cache */
    else if (QM) { if (QN == QCAP) { QCAP = QCAP ? 2 * QCAP : 1024; QO = realloc(QO, QCAP * 4); QV = realloc(QV, QCAP); } QO[QN] = (uint32_t)(idx - OA); QV[QN++] = r; }   /* indices ascend */
    else OUT[idx - OA] = r;
  }
}
static void dfs(int i, uint64_t part, int ns, int rsb) {   /* cells 0..i-1 still free; part = sum of the chosen digits * K^j */
  if (i == 0) { leaf(part); return; }
  int need = (ns < 2 ? 2 - ns : 0) + (rsb < 1 ? 1 : 0);
  if (need > i || ns + CAN[i] < 2) return;   /* too few cells left / too few cells that can still host a counted N/S piston */
  uint64_t w = KP[i - 1], labLo = (LO > PLB ? (LO - PLB) / N : 0), labHi = (HI - PLB + N - 1) / N;   /* labellings touching [LO, HI) */
  for (int dg = 0; dg < K; dg++) {
    uint64_t p2 = part + (uint64_t)dg * w;
    if (p2 >= labHi) break; if (p2 + w <= labLo) continue;
    DD[i - 1] = dg;
    int ok = 1; for (int q = 0; q < NLOC[i - 1] && ok; q++) ok = locOk(DD, LOCL[i - 1][q]);
    for (int q = 0; q < NSRC[i - 1] && ok; q++) ok = srcOk(CC, DD, SRCL[i - 1][q]);
    if (ok) dfs(i - 1, p2, ns + (ISN[dg] && OCCN[i - 1][0]) + (ISS[dg] && OCCN[i - 1][1]), rsb + ISRSB[dg]);
  }
}
static uint64_t xs = 88172645463325252ull;
static uint64_t rnd(void) { xs ^= xs << 13; xs ^= xs >> 7; xs ^= xs << 17; return xs; }
#ifdef LAZYSEARCH
/* ---- trace-guided ("lazy") search (PROTOTYPE, modes L / K). A state is NOT enumerated by index: the engine is run on a partial state, and the first time it
   reads the start content of a cell that is not decided yet (cget / cmut -> UM_ACCESS -> lzUnknown) that cell is decided on the spot: air, or one of the K
   codes (if the block budget N and the 4-cube bounding box allow it). The first option (air) is taken in place; the other options are explored by re-running
   the engine from scratch with the decision trail as a prefix (backtracking by re-execution, one engine run per leaf). Because a cell is decided only when the
   engine accesses it, every decided block IS accessed; a run that ends with fewer than N blocks decided has unread blocks missing (a smaller state, never
   flying) and is dropped; a run with exactly N decided blocks is a full state (all blocks accessed) = the only kind that can fly (lemma, see BF_PROBLEMS_FEATURES).
   The updated piston t is the block at the world-box centre (translation canonical); its 12 piston codes are tried one after the other. */
typedef struct { int p; int8_t opts[26]; int nopt, cur; uint8_t br; int8_t ob; } LzDec;   /* br: the decision had several options before a task prefix fixed it */
#define LZMAXD 600
static LzDec LT[LZMAXD]; static int LTN, LPREFIX, LRP;          /* decision trail, length, fixed prefix length, replay pointer */
static int LFIRE;   /* LZFIRE=1: the updated block t may be an observer that FIRES (scheduleTick(t, observer, 2) before tick 1, as umtest `fire x y z`) instead of a piston that gets one block update */
static int LTCODE, LTPOS, LNB, LNS, LRSB, LBLO[3], LBHI[3], LCLN, LCL[LZMAXD], LRANDOM, LCUTS = 1;
static P3 LTP3, LBP[MAXN]; static int LBC[MAXN]; static double LW;
static long LRUNS, LFULL, LPASS, LDEAD, LCUTN, LH[256]; static double LKT, LKF, LKP, LKT2, LKF2, LKP2; static long LKN;
static int LGUIDE, GN; static P3 GP[MAXN]; static int GC[MAXN];   /* mode F: decisions answered from a given state (debugging aid) */
static double LPAIR = 0.5;
static int LPRE[128], LPREN, LBD, LPLB, LDLAST; static unsigned long long LDR[4][32]; static unsigned long long LCT[4], LCN[4];   /* task prefix: option index to take at the first LPREN branching decisions of a run (mode W) */
static int LSX, LSZ, LGR[7][7][7], LNSP, LNSX[MAXN], LNSY[MAXN], LNSZ[MAXN], LNSD[MAXN], LHASSUP, LHASOBS, LHASTC, LHASTL, LSYM = 1, LSYMZ = 1;   /* LSYMZ: the north-south half of the mirror rule (Sigma z >= 0); OFF for fire roots: the north-south mirror is NOT an engine symmetry for fire / pulse starts (262 of 1041 known flying sets differ, 2026-12-08), the east-west one is (0 of 1041) */   /* LGR: decided cells around t (0 undecided, 1 air, 2 block); N/S pistons decided so far; Sigma x / z of the decided blocks */
static inline int lzCell(int x, int y, int z) { return (unsigned)(x + 3) < 7u && (unsigned)(y + 3) < 7u && (unsigned)(z + 3) < 7u ? LGR[x + 3][y + 3][z + 3] : 1; }   /* outside +-3 of t: air (a block there breaks the 4-cube) */
static int lzBlockOk(P3 q) {   /* bounding box of the decided blocks + q stays within SZ per axis */
  int v[3] = {q.x, q.y, q.z};
  for (int a = 0; a < 3; a++) { int lo = LNB ? (LBLO[a] < v[a] ? LBLO[a] : v[a]) : v[a], hi = LNB ? (LBHI[a] > v[a] ? LBHI[a] : v[a]) : v[a]; if (hi - lo + 1 > SZ) return 0; }
  return 1;
}
static void lzAddBlock(P3 q, int k) {
  int v[3] = {q.x, q.y, q.z};
  for (int a = 0; a < 3; a++) { if (!LNB || v[a] < LBLO[a]) LBLO[a] = v[a]; if (!LNB || v[a] > LBHI[a]) LBHI[a] = v[a]; }
  if (LNB == N - 2) LDLAST = LRP;   /* LNB is the count before this block: this is the (N-1)th block */
  LBP[LNB] = q; LBC[LNB++] = k; BS b = CODE[k]; LNS += ISN[k] || ISS[k]; LRSB += TY(b) == T_RSB; LSX += q.x; LSZ += q.z;
  LHASSUP |= ISSUP[k]; LHASOBS |= ISOBS[k]; LHASTC |= ISTC[k]; LHASTL |= ISTRLAGL[k];
  if (ISN[k] || ISS[k]) { LNSX[LNSP] = q.x; LNSY[LNSP] = q.y; LNSZ[LNSP] = q.z; LNSD[LNSP++] = ISN[k] ? -1 : 1; }
}
/* is the state still completable after deciding cell q as air (k < 0) or as block code k? (the option filter: an infeasible option is never offered, so no engine run is wasted on it) */
static int lzFeasible(P3 q, int k);
static int LSIG[64], LSIGINIT; static uint32_t LSTAMP[128], LGEN; static int8_t LSVAL[128];
static inline int lzFeasibleC(P3 q, int k) {   /* lzFeasible depends on the code only through this 7-bit signature: cache it per decision */
  if (k < 0) return lzFeasible(q, -1);
  if (!LSIGINIT) { for (int i = 0; i < K; i++) LSIG[i] = ISN[i] | ISS[i] << 1 | (TY(CODE[i]) == T_RSB) << 2 | ISSUP[i] << 3 | ISOBS[i] << 4 | ISTC[i] << 5 | ISTRLAGL[i] << 6; LSIGINIT = 1; }
  int g = LSIG[k]; if (LSTAMP[g] != LGEN) { LSTAMP[g] = LGEN; LSVAL[g] = (int8_t)lzFeasible(q, k); } return LSVAL[g];
}
static int lzFeasible(P3 q, int k) {
  int rem = N - LNB - (k >= 0), pot = 0, nN = 0, nS = 0;
  int rsb = LRSB + (k >= 0 && TY(CODE[k]) == T_RSB), sup = LHASSUP | (k >= 0 ? ISSUP[k] : 0), obs = LHASOBS | (k >= 0 ? ISOBS[k] : 0);
  int tc = LHASTC | (k >= 0 ? ISTC[k] : 0), tl = LHASTL | (k >= 0 ? ISTRLAGL[k] : 0);
  int lo[3] = {LBLO[0], LBLO[1], LBLO[2]}; int sx = LSX, sz = LSZ;
  if (k >= 0) { int v[3] = {q.x, q.y, q.z}; for (int a = 0; a < 3; a++) if (v[a] < lo[a]) lo[a] = v[a]; sx += q.x; sz += q.z; }
  for (int i = 0; i <= LNSP; i++) {   /* decided N/S pistons, then (i == LNSP) the new block if it is one */
    int x, y, z, d;
    if (i < LNSP) { x = LNSX[i]; y = LNSY[i]; z = LNSZ[i]; d = LNSD[i]; } else { if (k < 0 || !(ISN[k] || ISS[k])) break; x = q.x; y = q.y; z = q.z; d = ISN[k] ? -1 : 1; }
    int fx = x, fy = y, fz = z + d, f = (fx == q.x && fy == q.y && fz == q.z) ? (k >= 0 ? 2 : 1) : lzCell(fx, fy, fz);
    int ok = f == 2;
    if (!ok && f == 0 && rem > 0) { int hi[3]; int v[3] = {fx, fy, fz}; ok = 1; for (int a = 0; a < 3; a++) { int l = v[a] < lo[a] ? v[a] : lo[a]; int h = v[a] > LBHI[a] ? v[a] : LBHI[a]; if (k >= 0) { int qq = a == 0 ? q.x : a == 1 ? q.y : q.z; if (qq > h) h = qq; } (void)hi; if (h - l + 1 > SZ) ok = 0; } }
    pot += ok; if (f == 2) { if (d < 0) nN = 1; else nS = 1; }
  }
  int needNs = pot < 2 ? 2 - pot : 0, needRsb = !LFIRE && rsb < 1, needObs = tl && !obs, needSup = tc && !sup;
  if (needRsb + needObs + (needNs > needSup ? needNs : needSup) > rem) return 0;
  if (rem == 0 && nN && nS && !sup) return 0;   /* pull_support, state complete */
  if (LSYM) {
    int xm = lo[0] + SZ - 1, zm = lo[2] + SZ - 1;
    if (sx + rem * (xm < SZ - 1 ? xm : SZ - 1) < 0 || (LSYMZ && sz + rem * (zm < SZ - 1 ? zm : SZ - 1) < 0)) return 0;
  }
  return 1;
}
static int lzInfeasible(void) {   /* necessary conditions for ANY completion (each valid for the final state): too few blocks left for the count rules, or the mirror canonical rule Sigma x >= 0, Sigma z >= 0 cannot be reached */
  int rem = N - LNB, pot = 0;
  for (int i = 0; i < LNSP; i++) { int f = lzCell(LNSX[i], LNSY[i], LNSZ[i] + LNSD[i]); if (f == 2 || (f == 0 && rem > 0 && lzBlockOk((P3){LNSX[i], LNSY[i], LNSZ[i] + LNSD[i]}))) pot++; }
  int needNs = pot < 2 ? 2 - pot : 0, needRsb = !LFIRE && LRSB < 1, needObs = LHASTL && !LHASOBS, needSup = LHASTC && !LHASSUP;
  if (needRsb + needObs + (needNs > needSup ? needNs : needSup) > rem) return 1;
  if (LSYM) {
    int xm = LBLO[0] + SZ - 1, zm = LBLO[2] + SZ - 1;
    if (LSX + rem * (xm < SZ - 1 ? xm : SZ - 1) < 0 || (LSYMZ && LSZ + rem * (zm < SZ - 1 ? zm : SZ - 1) < 0)) return 1;
  }
  return 0;
}
static void lzUnknown(void *sv, int p) {
  St *s = sv; LzDec *d;
  P3 q = toP3(s, p); q.x -= LTP3.x; q.y -= LTP3.y; q.z -= LTP3.z;
  if (LCUTS && LRP >= LPREFIX && lzInfeasible()) { LCUTN++; longjmp(s->jb, 78); }   /* a replayed decision sits in the same state as in the previous run, where the check passed */
  if (LGUIDE) {
    int o = -1; for (int i = 0; i < GN; i++) if (GP[i].x == q.x && GP[i].y == q.y && GP[i].z == q.z) o = GC[i];
    printf("  read (%d,%d,%d): %s%s\n", q.x, q.y, q.z, o < 0 ? "air" : "block ", o < 0 ? "" : "code");
    s->bitOf[p] = o < 0 ? 1 : 2; LCL[LCLN++] = p; if (o >= 0) { lzAddBlock(q, o); Cell *c = cmut(s, p); c->bs = CODE[o]; } return;
  }
  if (LRP < LPREFIX) d = &LT[LRP];
  else {
    if (LRP >= LZMAXD) longjmp(s->jb, 254);
    d = &LT[LRP]; d->p = p; d->nopt = 0; d->cur = 0;
    if (!LCUTS || lzFeasible(q, -1)) d->opts[d->nopt++] = -1;
    LGEN++; if (LNB < N && lzBlockOk(q)) for (int k = 0; k < K; k++) if (!LCUTS || lzFeasibleC(q, k)) d->opts[d->nopt++] = (int8_t)k;
    if (d->nopt == 0) { LCUTN++; longjmp(s->jb, 78); }
    d->br = d->nopt > 1;
    d->ob = 0;
    if (d->br && LBD < LPREN) {   /* task prefix: exact index at the first branching decisions; with LPLB the last entry is only a lower bound (mode Y) */
      int ix = LPRE[LBD]; if (ix >= d->nopt) longjmp(s->jb, 79);
      if (LPLB && LBD == LPREN - 1) { for (int i = ix; i < d->nopt; i++) d->opts[i - ix] = d->opts[i]; d->nopt -= ix; }
      else { d->opts[0] = d->opts[ix]; d->nopt = 1; }
      d->ob = (int8_t)ix;
    }
    if (LRANDOM) {   /* importance sampling: air with probability LPAIR, every block option equally likely; LW = 1 / probability of the path */
      if (d->nopt == 1) d->cur = 0;
      else if ((double)(rnd() >> 11) * (1.0 / 9007199254740992.0) < LPAIR) { d->cur = 0; LW /= LPAIR; }
      else { d->cur = 1 + (int)(rnd() % (d->nopt - 1)); LW *= (d->nopt - 1) / (1.0 - LPAIR); }
    }
    LTN = LRP + 1;
  }
  if (d->p != p) { fprintf(stderr, "lazy replay diverged\n"); exit(3); }
  LBD += d->br; int o = d->opts[d->cur]; LRP++; LCL[LCLN++] = p;
  s->bitOf[p] = o < 0 ? 1 : 2;
  if ((unsigned)(q.x + 3) < 7u && (unsigned)(q.y + 3) < 7u && (unsigned)(q.z + 3) < 7u) LGR[q.x + 3][q.y + 3][q.z + 3] = o < 0 ? 1 : 2;
  if (o >= 0) { lzAddBlock(q, o); Cell *c = cmut(s, p); c->bs = CODE[o]; }
}
static int lzRun(int *gtOut) {
  St *s = ST; volatile int n = 1; LRP = 0; LBD = 0; LNB = 0; LNS = LRSB = 0; LCLN = 0; LSX = LSZ = LNSP = 0; LHASSUP = LHASOBS = LHASTC = LHASTL = 0; memset(LGR, 0, sizeof LGR);
  int code = setjmp(s->jb);
  if (code) { for (int i = 0; i < LCLN; i++) s->bitOf[LCL[i]] = 0; *gtOut = n; return code; }
  um_reset(s, WO.x - MG - 1, WO.y - MG - 1, WO.z - MG - 1);
  P3 tw = {WO.x + WS.x / 2, WO.y + WS.y / 2, WO.z + WS.z / 2}; LTP3 = tw; LTPOS = toIx(s, tw);
  s->bitOf[LTPOS] = 2; LCL[LCLN++] = LTPOS; { P3 z = {0, 0, 0}; lzAddBlock(z, LTCODE); } LGR[3][3][3] = 2; writeCell(s, LTPOS, CODE[LTCODE]);
  if (LFIRE && TY(CODE[LTCODE]) == T_OBS) scheduleTick(s, LTPOS, T_OBS, 2); else addAndRun(s, NF, uSimple(LTPOS, T_AIR));
  serverTick(s, NF);
  int r = outOfWorld(s, n, 0) ? OUT_OF_WORLD : um_classify(s, TMAX, &n, outOfWorld, 0);
  for (int i = 0; i < LCLN; i++) s->bitOf[LCL[i]] = 0;
  *gtOut = n; return r;
}
static int LPRINT = 1, LPRINTTHR = 240; 
static double LWHY[10], LDM[16], LCM[16]; static int LWHYK;   /* LDM / LCM: weight of dead-end / count-cut leaves by number of blocks decided */   /* first failing prune of the last full state (probe statistics): 1 range, 2 mirror placement, 3 counts, 4 local rules, 5 source_useful, 6 mirror labelling, 7 powered */
static int lzLeaf(int r, int gt, int prune) {   /* r: outcome byte of a finished run; 1 = counted as a state that passes the prunes */
  LWHYK = 0;
  (void)gt;
  if (r >= 77 && r <= 79) { LDEAD++; return 0; }   /* cut / aborted / empty task subtree */
  if (LNB != N) {
#ifdef LZTIME
    if (LNB == N - 1) { int R = LRP - LDLAST; if (R > 3) R = 3; int nd = (LHASTL && !LHASOBS) | (LRSB < 1) << 1 | (LNS < 2) << 2 | (LHASTC && !LHASSUP) << 3; LDR[R][nd]++; }
#endif
    LDEAD++; return 0; }
  LFULL++;
  int ord[MAXN], cc[MAXN], dd[MAXN], mn[3] = {99, 99, 99};
  for (int i = 0; i < N; i++) { int v[3] = {LBP[i].x, LBP[i].y, LBP[i].z}; for (int a = 0; a < 3; a++) if (v[a] < mn[a]) mn[a] = v[a]; }
  for (int i = 0; i < N; i++) { ord[i] = i; }
  int key[MAXN]; for (int i = 0; i < N; i++) key[i] = (LBP[i].x - mn[0]) + SZ * ((LBP[i].y - mn[1]) + SZ * (LBP[i].z - mn[2]));
  for (int a = 1; a < N; a++) { int v = ord[a], b = a - 1; while (b >= 0 && key[ord[b]] > key[v]) { ord[b + 1] = ord[b]; b--; } ord[b + 1] = v; }
  int t = 0; for (int i = 0; i < N; i++) { cc[i] = key[ord[i]]; dd[i] = LBC[ord[i]]; if (ord[i] == 0) t = i; }
  if (prune) {
    if (!placementOk(cc) || !placementCanon(cc)) { LWHYK = 1; return 0; }
    if (LSYM) { if (LSX < 0 || (LSYMZ && LSZ < 0)) { LWHYK = 2; return 0; } SYMP = 0; }
    else { int mc = mirrorCmp(cc); if (mc < 0) { LWHYK = 2; return 0; } SYMP = mc == 0; }
    placementPrep(cc); for (int i = 0; i < N; i++) { CP[i] = cellP(cc[i]); CC[i] = cc[i]; DD[i] = dd[i]; CB[i] = CODE[dd[i]]; }
    if (!labelOkG(dd)) { LWHYK = 3; return 0; }
    for (int i = 0; i < N; i++) if (!locOk(dd, i)) { LWHYK = 4; return 0; }
    for (int i = 0; i < N; i++) if (!srcOk(cc, dd, i)) { LWHYK = 5; return 0; }
    if (!labelOk(cc, dd)) { LWHYK = 4; return 0; }
    if (!LSYM && SYMP && !mirrorKeep(dd)) { LWHYK = 6; return 0; }
    uint32_t rsbm = 0; for (int i = 0; i < N; i++) rsbm |= (uint32_t)(TY(CB[i]) == T_RSB) << i;
    if (LFIRE ? TY(CB[t]) != T_OBS : (!isPiston(CB[t]) || !(rsbm & NEAR3[t]) || !poweredL(CP[t], (int)FA(CB[t])))) { LWHYK = 7; return 0; }   /* fire roots: t is an observer that fires; no redstone block needed */
  }
  LPASS++; LH[r]++;
  if (LPRINT == 2 || (LPRINT == 3 && (r >= LPRINTTHR || r == 250)) || (LPRINT == 1 && (r >= 240 || r == 250))) { for (int i = 0; i < N; i++) printf("%d ", cc[i]); for (int i = 0; i < N; i++) printf("%d ", dd[i]); printf("%d %d %d\n", t, r, gt); fflush(stdout); }
  return 1;
}
static void lzAll(long maxLeaves, int prune) {
  for (int tc = 0; tc < K; tc++) {
    if (LFIRE ? TY(CODE[tc]) != T_OBS : !isPiston(CODE[tc])) continue;
    LTCODE = tc; LTN = 0; LPREFIX = 0;
    for (;;) {
      int gt; int r = lzRun(&gt); LRUNS++; lzLeaf(r, gt, prune);
      if (maxLeaves && LRUNS >= maxLeaves) return;
      int j = LTN - 1; while (j >= 0 && LT[j].cur + 1 >= LT[j].nopt) j--;
      if (j < 0) break;
      LT[j].cur++; LTN = j + 1; LPREFIX = LTN;
    }
  }
}
static void lzProbe(long n, int prune) {   /* Knuth estimator: n random descents; E[weight] = number of leaves of the decision tree (runs of the full search) */
  int npist = 0, pc[64]; for (int k = 0; k < K; k++) if (LFIRE ? TY(CODE[k]) == T_OBS : isPiston(CODE[k])) pc[npist++] = k;
  for (long i = 0; i < n; i++) {
    LRANDOM = 1; LW = 1; LTN = 0; LPREFIX = 0; int ti = (int)(rnd() % npist); LTCODE = pc[ti]; LW *= npist;
    int gt; int r = lzRun(&gt); LRUNS++; long pass0 = LPASS, full0 = LFULL; int ok = lzLeaf(r, gt, prune);
    (void)pass0; (void)full0;
    double f = (LNB == N && r != 77 && r != 78) ? LW : 0, pp = ok ? LW : 0;
    if (f > 0) LWHY[ok ? 0 : LWHYK] += LW; else if (r == 78) LCM[LNB] += LW; else LDM[LNB] += LW;
    LKT += LW; LKF += f; LKP += pp; LKT2 += LW * LW; LKF2 += f * f; LKP2 += pp * pp; LKN++;
  }
  LRANDOM = 0;
}
#endif

int main(int argc, char **argv) {
  if (argc < 13) { fprintf(stderr, "usage: umcube SPEC tmax wox woy woz wsx wsy wsz SIZE N (J lo hi | B seed n | V seed n | T seed n | M seed n | S idx | E x)\n"); return 2; }
  readSpec(argv[1]); TMAX = atoi(argv[2]);
  P3 wo = {atoi(argv[3]), atoi(argv[4]), atoi(argv[5])}, ws = {atoi(argv[6]), atoi(argv[7]), atoi(argv[8])}; WO = wo; WS = ws;
  SZ = atoi(argv[9]); N = atoi(argv[10]);
  if (WS.x > WMAX || WS.y > WMAX || WS.z > WMAX || WS.x < SZ || WS.y < SZ || WS.z < SZ || SZ < 1 || SZ > 6 || N < 1 || N > MAXN) { fprintf(stderr, "bad world / cube size / N\n"); return 2; }
  for (int c = 0; c < SZ * SZ * SZ; c++) { P3 p = {c % SZ, (c / SZ) % SZ, c / (SZ * SZ)}; CELLTAB[c] = p; }
  binom(SZ * SZ * SZ); KP[0] = 1; for (int i = 1; i <= N; i++) KP[i] = KP[i - 1] * K;
  for (int i = 0; i < K; i++) { BS b = CODE[i]; ISN[i] = isPiston(b) && FA(b) == D_NORTH; ISS[i] = isPiston(b) && FA(b) == D_SOUTH; ISRSB[i] = TY(b) == T_RSB;
    ISSUP[i] = (isPiston(b) && B2(b)) || TY(b) == T_SLIME; MIRC[i] = -1;
    ISSL[i] = TY(b) == T_SLIME; ISTRAP[i] = TY(b) == T_TRAP; ISACT[i] = isPiston(b) || TY(b) == T_SLIME || TY(b) == T_OBS || TY(b) == T_RSB;
    ISPLAIN[i] = TY(b) == T_SAND || TY(b) == T_GLASS || TY(b) == T_LAMP || TY(b) == T_TERRA || TY(b) == T_TRAP;
    ISOBS[i] = TY(b) == T_OBS; ISTC[i] = TY(b) == T_TERRA; ISTRLAGL[i] = TY(b) == T_TRAP || TY(b) == T_LAMP || TY(b) == T_GLASS; }
  for (int i = 0; i < K; i++) { BS b = CODE[i], m = b; int t = TY(b);
    if ((t == T_PISTON || t == T_OBS || t == T_TERRA || t == T_TRAP) && (FA(b) == D_EAST || FA(b) == D_WEST)) m = (b & ~(7u << 4)) | ((BS)(FA(b) == D_EAST ? D_WEST : D_EAST) << 4);
    for (int j = 0; j < K; j++) if (CODE[j] == m) MIRC[i] = j;
    { BS z = b; if ((t == T_PISTON || t == T_OBS) && (FA(b) == D_NORTH || FA(b) == D_SOUTH)) z = (b & ~(7u << 4)) | ((BS)(FA(b) == D_NORTH ? D_SOUTH : D_NORTH) << 4);
      MIRZ[i] = i; for (int j = 0; j < K; j++) if (CODE[j] == z) MIRZ[i] = j; }   /* terracotta / trapdoor: kept as is (user: orientation does not matter) */
    if (MIRC[i] < 0) { fprintf(stderr, "alphabet is not closed under the east-west mirror\n"); return 2; } }
  for (int i = 0; i < K; i++) MIRXZ[i] = MIRZ[MIRC[i]];
  NLAB = KP[N]; PB = NLAB * N; NPL = BINO[SZ * SZ * SZ][N]; uint64_t tot = NPL * PB;
  ST = calloc(1, sizeof(St)); for (long i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;
  long nsim = 0, ngt = 0; double t0 = now(); int c[MAXN], d[MAXN]; char mode = argv[11][0];
  if (mode == 'S') {
    uint64_t idx = strtoull(argv[12], 0, 10); int t = (int)(idx % N); uint64_t lab = (idx / N) % NLAB; unrankPl(idx / PB, c); digits(lab, d); placementCanon(c);
    for (int i = 0; i < N; i++) { char b[96]; P3 p = worldP(c[i]); bsStr(CODE[d[i]], b); printf("%d %d %d %s\n", p.x, p.y, p.z, b); }
    if (isPiston(CODE[d[t]])) { P3 p = worldP(c[t]); printf("update %d %d %d\n", p.x, p.y, p.z); }
    return 0;
  }
  if (mode == 'W') { TRACE = 1; mode = 'E'; }
  if (mode == 'E') {   /* E x (dummy arg): stdin lines "c_0 .. c_{N-1} d_0 .. d_{N-1} t" (cell numbers, code digits, updated block index); NO prunes: prints "outcome gt" per line */
    int cc[MAXN], dd[MAXN], t;
    for (;;) {
      int ok = 1; for (int i = 0; i < N && ok; i++) ok = scanf("%d", &cc[i]) == 1; for (int i = 0; i < N && ok; i++) ok = scanf("%d", &dd[i]) == 1; ok = ok && scanf("%d", &t) == 1;
      if (!ok) break; placementCanon(cc); placementPrep(cc); setCells(cc, dd); int gt = 0, r = isPiston(CODE[dd[t]]) ? simulate(cc, dd, t, &gt) : 255, np = 0;
      for (int i = 0; i < N; i++) np += isPiston(CB[i]) && poweredL(CP[i], (int)FA(CB[i]));   /* third column: number of pistons powered at the start */
      printf("%d %d %d\n", r, gt, np);
    }
    return 0;
  }
#ifdef LAZYSEARCH
  if (mode == 'L' || mode == 'K' || mode == 'F' || mode == 'X' || mode == 'Y') {   /* L maxruns prune(0/1) [print(0/1)]: exhaustive trace-guided search; K n seed: Knuth probes (prune = 1) */
    { const char *fe = getenv("LZFIRE"); LFIRE = fe && atoi(fe); LSYMZ = !LFIRE; }
    long arg = mode == 'Y' ? 0 : atol(argv[12]); int prune = 1; double t0l = now(); (void)t0l;
    if (mode == 'X') {   /* X taskLo taskHi [printThreshold]: tasks = (piston code index, option index of the first LZD branching decisions, base 26); id = ((t * 26 + i1) * 26 + i2) ... ; prints one line per notable state (outcome >= threshold or 250) and a final stats line */
      long tlo = atol(argv[12]), thi = atol(argv[13]); int thr = argc > 14 ? atoi(argv[14]) : 240; int D = getenv("LZD") ? atoi(getenv("LZD")) : 4; int pc[64], np = 0; for (int k = 0; k < K; k++) if (LFIRE ? TY(CODE[k]) == T_OBS : isPiston(CODE[k])) pc[np++] = k;
      long per = 1; for (int i = 0; i < D; i++) per *= 26;
      LPRINT = 3; LPRINTTHR = thr;
      for (long id = tlo; id < thi; id++) {
        long r = id; for (int i = D - 1; i >= 0; i--) { LPRE[i] = (int)(r % 26); r /= 26; } if (r >= np) break; LPREN = D; LTCODE = pc[r];
        LTN = 0; LPREFIX = 0;
        for (;;) {
          int gt; int rr = lzRun(&gt);
          int dup = 0; for (int i = LBD; i < LPREN; i++) if (LPRE[i]) dup = 1;   /* the run had fewer than LPREN branching decisions: it belongs to the task whose unused prefix entries are all 0 */
          if (!dup && rr != 79) { LRUNS++; lzLeaf(rr, gt, 1); }
          int j = LTN - 1; while (j >= 0 && LT[j].cur + 1 >= LT[j].nopt) j--;
          if (j < 0) break;
          LT[j].cur++; LTN = j + 1; LPREFIX = LTN;
        }
      }
      printf("STATS %ld %ld %ld %ld %ld", LRUNS, LFULL, LPASS, LDEAD, LCUTN); for (int i = 0; i < 256; i++) if (LH[i]) printf(" %d:%ld", i, LH[i]); printf("\n");
      return 0; }
    if (mode == 'Y') {   /* Y: persistent worker. stdin lines "tindex budget threshold k p1..pk" = the search tree of piston code tindex below the prefix (p1..p(k-1) exact, pk a lower bound on the option index of the k-th branching decision); runs until finished or `budget` engine runs are used, then prints the unexplored part as "K tindex k p1..pk" lines (each a task of the same form) and a STATS line */
      int pc[64], np = 0; for (int k = 0; k < K; k++) if (LFIRE ? TY(CODE[k]) == T_OBS : isPiston(CODE[k])) pc[np++] = k;
      printf("NP %d\n", np); fflush(stdout); LPRINT = 3;
      long tix, budget; int thr, k;
      while (scanf("%ld %ld %d %d", &tix, &budget, &thr, &k) == 4) {
        for (int i = 0; i < k; i++) if (scanf("%d", &LPRE[i]) != 1) return 4;
        LPREN = k; LPLB = k > 0; LPRINTTHR = thr; LTCODE = pc[tix]; LTN = 0; LPREFIX = 0;
        LRUNS = LFULL = LPASS = LDEAD = LCUTN = 0; memset(LH, 0, sizeof LH);
        for (;;) {
#ifdef LZTIME
          unsigned long long c0 = __builtin_ia32_rdtsc();
#endif
          int gt; int rr = lzRun(&gt); int pass = 0, full0 = LFULL;
          if (rr != 79) { LRUNS++; pass = lzLeaf(rr, gt, 1); }
#ifdef LZTIME
          { int cat = rr == 78 ? 0 : (LFULL == full0 ? 1 : (pass ? 2 : 3)); LCT[cat] += __builtin_ia32_rdtsc() - c0; LCN[cat]++; }
#endif
          if (LRUNS >= budget) {
            int ch[LZMAXD], nb = 0;
            for (int i = 0; i < LTN; i++) { LzDec *e = &LT[i]; if (!e->br) continue;
              if (e->cur + 1 < e->nopt) { printf("K %ld %d", tix, nb + 1); for (int b = 0; b < nb; b++) printf(" %d", ch[b]); printf(" %d\n", e->ob + e->cur + 1); }
              ch[nb++] = e->ob + e->cur; }
            break;
          }
          int j = LTN - 1; while (j >= 0 && LT[j].cur + 1 >= LT[j].nopt) j--;
          if (j < 0) break;
          LT[j].cur++; LTN = j + 1; LPREFIX = LTN;
        }
        printf("STATS %ld %ld %ld %ld %ld", LRUNS, LFULL, LPASS, LDEAD, LCUTN); for (int i = 0; i < 256; i++) if (LH[i]) printf(" %d:%ld", i, LH[i]); printf("\n"); fflush(stdout);
      }
#ifdef LZTIME
      { unsigned long long tot = 0; for (int r = 0; r < 4; r++) for (int n = 0; n < 16; n++) tot += LDR[r][n];
        fprintf(stderr, "dead ends with N-1 blocks: %llu. by reads after the (N-1)th block (0,1,2,3+) and remaining needs (bit0 obs, bit1 rsb, bit2 two N/S pistons, bit3 support):\n", tot);
        for (int r = 0; r < 4; r++) { fprintf(stderr, "  reads=%d:", r); for (int n = 0; n < 16; n++) if (LDR[r][n]) fprintf(stderr, " needs%02d:%.1f%%", n, 100.0 * LDR[r][n] / tot); fprintf(stderr, "\n"); } }
      { const char *nm[4] = {"count-cut", "dead end", "full, passes", "full, fails a prune"}; unsigned long long tt = 0; for (int i = 0; i < 4; i++) tt += LCT[i]; for (int i = 0; i < 4; i++) fprintf(stderr, "%-22s runs %12llu (%4.1f%%)  time %4.1f%%  %6.0f cycles/run\n", nm[i], LCN[i], 100.0 * LCN[i] / (LCN[0] + LCN[1] + LCN[2] + LCN[3]), 100.0 * LCT[i] / tt, LCN[i] ? (double)LCT[i] / LCN[i] : 0.0); }
#endif
      return 0; }
    if (mode == 'F') { /* F x: stdin lines "c_0..c_{N-1} d_0..d_{N-1} t": run the lazy engine with the decisions taken from that state, print the reads */
      int cc[MAXN], dd[MAXN], t; LGUIDE = 1; LCUTS = argc > 13 ? atoi(argv[13]) : 1;
      while (1) { int ok = 1; for (int i = 0; i < N && ok; i++) ok = scanf("%d", &cc[i]) == 1; for (int i = 0; i < N && ok; i++) ok = scanf("%d", &dd[i]) == 1; ok = ok && scanf("%d", &t) == 1; if (!ok) break;
        GN = 0; P3 tp = cellP(cc[t]); for (int i = 0; i < N; i++) { P3 p = cellP(cc[i]); P3 q = {p.x - tp.x, p.y - tp.y, p.z - tp.z}; if (i != t) { GP[GN] = q; GC[GN++] = dd[i]; } }
        LTCODE = dd[t]; int gt; int r = lzRun(&gt); printf("-> outcome %d gt %d, decided blocks %d of %d, count-cut %s\n", r, gt, LNB, N, r == 78 ? "YES" : "no"); }
      return 0; }
    if (mode == 'L') { prune = argc > 13 ? atoi(argv[13]) : 1; LPRINT = argc > 14 ? atoi(argv[14]) : 1; lzAll(arg, prune); }
    else { xs = (argc > 13 ? strtoull(argv[13], 0, 10) : 1) * 2654435761ull + 88172645463325252ull; LPRINT = 0; if (argc > 14) LPAIR = atof(argv[14]); lzProbe(arg, 1); }
    double dt = now() - t0l;
    fprintf(stderr, "lazy N=%d: %ld engine runs, %ld full states (N blocks, all accessed), %ld pass the prunes, %ld dead ends/cuts, %ld count-cuts, %.2f s (%.2f us/run)\n", N, LRUNS, LFULL, LPASS, LDEAD, LCUTN, dt, 1e6 * dt / (LRUNS ? LRUNS : 1));
    if (mode == 'K') { const char *nm[8] = {"PASS", "interaction_range", "mirror(placement)", "count rules (2 N/S pistons, source, pull, tc, obs)", "slime/plain/trapdoor neighbour rules", "source_useful", "mirror(labelling)", "updated piston not powered"};
      double n = LKN; fprintf(stderr, "dead-end leaves by number of decided blocks (estimate):"); for (int i = 1; i < N; i++) fprintf(stderr, " M=%d: ended %.3g, cut %.3g;", i, LDM[i] / n, LCM[i] / n); fprintf(stderr, "\n");
      fprintf(stderr, "full states by FIRST failing prune (estimate):"); for (int i = 0; i < 8; i++) fprintf(stderr, "\n    %-52s %.3g (%.1f%%)", nm[i], LWHY[i] / n, 100 * LWHY[i] / (LKF ? LKF : 1)); fprintf(stderr, "\n"); fprintf(stderr, "probe estimate (mean +- stderr): runs %.4g +- %.2g, full states %.4g +- %.2g, pass %.4g +- %.2g\n", LKT / n, sqrt((LKT2 / n - (LKT / n) * (LKT / n)) / n), LKF / n, sqrt((LKF2 / n - (LKF / n) * (LKF / n)) / n), LKP / n, sqrt((LKP2 / n - (LKP / n) * (LKP / n)) / n)); }
    fprintf(stderr, "outcomes of the states passing the prunes:"); for (int i = 0; i < 256; i++) if (LH[i]) fprintf(stderr, " %d:%ld", i, LH[i]); fprintf(stderr, "\n");
    return 0;
  }
#endif
  if (argc != 14) { fprintf(stderr, "J lo hi | B seed n | V seed n | T seed n\n"); return 2; }
  uint64_t a = strtoull(argv[12], 0, 10), b = strtoull(argv[13], 0, 10);
  if (mode == 'R') { RM = 1; MEMO = 0; mode = 'J'; }   /* research output needs the real access mask of every state: no cache */
  if (mode == 'P') { MEMO = 0; mode = 'Q'; }   /* Q without the memo */
  if (mode == 'Y') { MVERIFY = 1; mode = 'Q'; }   /* Q with the memo, every hit re-simulated and compared */
  if (mode == 'J' || mode == 'Q') {   /* Q: sparse reply = uint32 count, count x uint32 offsets (from lo), count x outcome byte; every other index is 255 */
    QM = mode == 'Q';
    if (b > tot || a > b) { fprintf(stderr, "range outside 0..%llu\n", (unsigned long long)tot); return 2; }
    if (!QM && !RM) { OUT = malloc(b - a + 1); memset(OUT, 255, b - a); } OA = a; LO = a; HI = b; NSIM = NGT = 0;
    for (uint64_t pl = a / PB; a < b && pl <= (b - 1) / PB; pl++) {
      PLB = pl * PB; unrankPl(pl, CC); if (!placementOk(CC) || !placementCanon(CC)) continue;
      int mc = mirrorCmp(CC); if (mc < 0) continue; SYMP = mc == 0;   /* mirror */
      placementPrep(CC); for (int i = 0; i < N; i++) CP[i] = cellP(CC[i]);
      memoNewPlacement(); dfs(N, 0, 0, 0);
    }
    if (QM) { uint32_t q = (uint32_t)QN; fwrite(&q, 4, 1, stdout); fwrite(QO, 4, QN, stdout); fwrite(QV, 1, QN, stdout); } else if (!RM) fwrite(OUT, 1, b - a, stdout); nsim = NSIM; ngt = NGT;
  } else {   /* B, V, T: random states that pass the prunes (V: all but updated_powered; B, T: all) */
    xs = a + 88172645463325252ull; long tested = 0, unp = 0, viol = 0, pdead = 0, mism = 0, acc = 0;
    for (long tries = 0; tested < (long)b && tries < 100000 * (long)b + 1000000; tries++) {
      uint64_t idx = rnd() % tot; int t = (int)(idx % N);
      unrankPl(idx / PB, c); digits((idx / N) % NLAB, d);
      if (!placementOk(c) || !placementCanon(c)) continue; placementPrep(c); if (!labelOk(c, d) || !isPiston(CODE[d[t]])) continue;
      setCells(c, d); int pw = poweredL(CP[t], (int)FA(CODE[d[t]])), gt, r;
      if (mode == 'V') {
        r = simulate(c, d, t, &gt); tested++;
        if (!pw) { unp++; if (r != 1) { viol++; if (viol <= 5) fprintf(stderr, "VIOLATION idx %llu byte %d\n", (unsigned long long)idx, r); } } else if (r == 1) pdead++;
        continue;
      }
      if (!pw) continue;
      if (mode == 'Z') {   /* north-south mirror: the state and its mirror image (same trigger piston) */
        r = simulate(c, d, t, &gt); mirrorImages(c); int d2[MAXN]; for (int i = 0; i < N; i++) d2[i] = MIRZ[d[i]];
        int r2 = simulate(MGI[1], d2, t, &gt); tested++;
        if (r != r2) { mism++; if ((r > 240 || r2 > 240 || (r == 1) != (r2 == 1))) acc++; if (mism <= 5) fprintf(stderr, "Z MISMATCH idx %llu: %d vs %d\n", (unsigned long long)idx, r, r2); }
        continue;
      }
      if (mode == 'M') {   /* mirror: simulate the state and its east-west mirror image (same trigger piston) */
        r = simulate(c, d, t, &gt); mirrorImages(c); int c2[MAXN], d2[MAXN]; for (int i = 0; i < N; i++) { c2[i] = MGI[0][i]; d2[i] = MIRC[d[i]]; }
        int r2 = simulate(c2, d2, t, &gt); tested++;
        if (r != r2) { mism++; if ((r > 240 || r2 > 240 || (r == 1) != (r2 == 1))) acc++; if (mism <= 5) fprintf(stderr, "M MISMATCH idx %llu: %d vs %d\n", (unsigned long long)idx, r, r2); }
        continue;
      }
      if (mode == 'T') {
        SHIFT[0] = SHIFT[1] = SHIFT[2] = 0; r = simulate(c, d, t, &gt);
        int sh[3]; for (int k = 0; k < 3; k++) SHIFT[k] = sh[k] = (int)(rnd() % (SZ - EXT3[k] + 1));   /* any translation inside the cube */
        int r2 = simulate(c, d, t, &gt); SHIFT[0] = SHIFT[1] = SHIFT[2] = 0; tested++;
        if (r != r2) { mism++; if (mism <= 5) fprintf(stderr, "T MISMATCH idx %llu: %d vs %d (shift %d %d %d)\n", (unsigned long long)idx, r, r2, sh[0], sh[1], sh[2]); }
        continue;
      }
      acc += simulate(c, d, t, &gt); nsim++; ngt += gt; tested++;
    }
    if (mode == 'V') { printf("V %ld %ld %ld %ld\n", tested, unp, viol, pdead); return 0; }
    if (mode == 'T') { printf("T %ld %ld\n", tested, mism); return 0; }
    if (mode == 'Z') { printf("Z %ld %ld %ld\n", tested, mism, acc); return 0; }
    if (mode == 'M') { printf("M %ld %ld %ld\n", tested, mism, acc); return 0; }
    if (acc == 42) puts("");
  }
  double t1 = now();
  if (NHIT || NREAL) fprintf(stderr, "umcube memo: %ld leaves, %ld simulated, %ld answered from the cache (%.1f%%)%s\n", NSIM, NREAL, NHIT, NSIM ? 100.0 * NHIT / NSIM : 0.0, MVERIFY ? (NVIOL ? " VIOLATIONS!" : ", 0 violations") : "");
  if (NVIOL) return 3;
  fprintf(stderr, "umcube: %ld sims, %ld gt, %.3f s, %.2f us/sim\n", nsim, ngt, t1 - t0, 1e6 * (t1 - t0) / (nsim ? nsim : 1));
  return 0;
}
