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
#include "engine/umrun.h"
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
static int simulate(const int *c, const int *d, int t, int *gtOut) {
  St *s = ST; volatile int n = 1;
  int code = setjmp(s->jb);
  if (code) { *gtOut = n; return code; }
  um_reset(s, WO.x - MG - 1, WO.y - MG - 1, WO.z - MG - 1);
  for (int i = 0; i < N; i++) writeCell(s, toIx(s, worldP(c[i])), CODE[d[i]]);   /* silent placement */
  addAndRun(s, NF, uSimple(toIx(s, worldP(c[t])), T_AIR));                       /* update (umtest `update`) */
  serverTick(s, NF);
  int r = outOfWorld(s, n, 0) ? OUT_OF_WORLD : um_classify(s, TMAX, &n, TRACE ? traceHook : outOfWorld, 0);
  *gtOut = n; return r;
}
static void readSpec(const char *f) {
  FILE *fp = fopen(f, "r"); if (!fp) { perror(f); exit(2); }
  if (fscanf(fp, "%d", &K) != 1 || K < 1 || K > 63) { fprintf(stderr, "bad spec\n"); exit(2); }
  for (int i = 0; i < K; i++) { unsigned v; if (fscanf(fp, "%u", &v) != 1) { fprintf(stderr, "bad spec\n"); exit(2); } CODE[i] = v; }
  fclose(fp);
}
/* ---- J mode: depth-first labelling search of one placement over the index range [lo, hi) */
static uint8_t *OUT; static uint64_t OA, LO, HI, PLB; static int CC[MAXN], DD[MAXN], ISRSB[64], SYMP; static long NSIM, NGT; static int QM; static uint32_t *QO; static uint8_t *QV; static long QN, QCAP;   /* QM: sparse output (mode Q) */
static void leaf(uint64_t lab) {
  for (int i = 0; i < N; i++) CB[i] = CODE[DD[i]];
  if (!labelOk(CC, DD) || (SYMP && !mirrorKeep(DD))) return;
  uint32_t rsbm = 0; for (int i = 0; i < N; i++) rsbm |= (uint32_t)(TY(CB[i]) == T_RSB) << i;
  for (int t = 0; t < N; t++) {
    uint64_t idx = PLB + lab * N + t; if (idx < LO || idx >= HI) continue;
    if (!isPiston(CB[t]) || !(rsbm & NEAR3[t]) || !poweredL(CP[t], (int)FA(CB[t]))) continue;   /* updated_powered: only a redstone block can power at the start, and only within Manhattan 3 */   /* updated_powered */
    int gt; uint8_t r = (uint8_t)simulate(CC, DD, t, &gt); NSIM++; NGT += gt;
    if (QM) { if (QN == QCAP) { QCAP = QCAP ? 2 * QCAP : 1024; QO = realloc(QO, QCAP * 4); QV = realloc(QV, QCAP); } QO[QN] = (uint32_t)(idx - OA); QV[QN++] = r; }   /* indices ascend */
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
  if (argc != 14) { fprintf(stderr, "J lo hi | B seed n | V seed n | T seed n\n"); return 2; }
  uint64_t a = strtoull(argv[12], 0, 10), b = strtoull(argv[13], 0, 10);
  if (mode == 'J' || mode == 'Q') {   /* Q: sparse reply = uint32 count, count x uint32 offsets (from lo), count x outcome byte; every other index is 255 */
    QM = mode == 'Q';
    if (b > tot || a > b) { fprintf(stderr, "range outside 0..%llu\n", (unsigned long long)tot); return 2; }
    if (!QM) { OUT = malloc(b - a + 1); memset(OUT, 255, b - a); } OA = a; LO = a; HI = b; NSIM = NGT = 0;
    for (uint64_t pl = a / PB; a < b && pl <= (b - 1) / PB; pl++) {
      PLB = pl * PB; unrankPl(pl, CC); if (!placementOk(CC) || !placementCanon(CC)) continue;
      int mc = mirrorCmp(CC); if (mc < 0) continue; SYMP = mc == 0;   /* mirror */
      placementPrep(CC); for (int i = 0; i < N; i++) CP[i] = cellP(CC[i]);
      dfs(N, 0, 0, 0);
    }
    if (QM) { uint32_t q = (uint32_t)QN; fwrite(&q, 4, 1, stdout); fwrite(QO, 4, QN, stdout); fwrite(QV, 1, QN, stdout); } else fwrite(OUT, 1, b - a, stdout); nsim = NSIM; ngt = NGT;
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
  fprintf(stderr, "umcube: %ld sims, %ld gt, %.3f s, %.2f us/sim\n", nsim, ngt, t1 - t0, 1e6 * (t1 - t0) / (nsim ? nsim : 1));
  return 0;
}
