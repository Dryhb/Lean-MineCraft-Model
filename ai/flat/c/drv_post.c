/* drv_post.c: POST-ANALYSIS driver (testing/bruteforce/postanalysis.py) on engine/umengine.h + engine/umrun.h (engine not modified).
   For one block set it tries EVERY trigger and reports the ones that give a flying machine, with its period and displacement:
     update u : one block update (umtest `update`) delivered to each block of the set (as the cube search: addAndRun(uSimple(pos, AIR)))
     fire   f : each observer of the set fires (umtest `fire`: scheduleTick(pos, T_OBS, 2) before tick 1)
     pulse  p : a redstone block in each AIR cell face-adjacent to the set, for 1 gt (umtest `pulse`: placed before tick 1, removed after it)
   Placement = drv_cube.c's: silent writeCell, the block set's bounding box centred in the world box [wo, wo + ws) (same world coordinates as the
   search), then serverTick + the repeat detection of umrun.h (um_classify), extended with the period (ticks between the two equal snapshots)
   and the displacement (shift of the min corner over one period). No out-of-world hook: the engine box (BX = 40) is larger than the world box.
     umpost tmax wox woy woz wsx wsy wsz      stdin: one block set per line "n x_1 y_1 z_1 bs_1 ... x_n y_n z_n bs_n" (local coords >= 0, packed BS)
       stdout per line: "ntried nfly" then nfly x " k x y z p dx dy dz cyc" (k = u/f/p, x y z local coords of the trigger cell, cyc = hex id of the periodic cycle reached: smallest snapshot hash) */
#include "engine/umrun.h"
#define MAXB 64
static int TMAX; static P3 WO, WS; static St *ST;
static int NB; static P3 LP[MAXB]; static BS LB2[MAXB]; static int MN[3], EX[3];

static int SH[3];   /* env UMSHIFT=dx,dy,dz: extra translation of the whole block set (translation-invariance check; the search assumes it) */
static P3 wp(P3 p) { P3 q = {p.x - MN[0] + WO.x + (WS.x - EX[0]) / 2 + SH[0], p.y - MN[1] + WO.y + (WS.y - EX[1]) / 2 + SH[1], p.z - MN[2] + WO.z + (WS.z - EX[2]) / 2 + SH[2]}; return q; }

static int classifyP(St *s, int tmax, volatile int *n, int *per, P3 *disp, uint64_t *cyc) {   /* = um_classify + period / displacement / cycle id */
  static Snap hist[1024]; static int hgt[1024]; int nh = 0;
  cuse = tuse = 0;
  for (int it = 0; it < tmax; it++) {
    if (s->nticks == 0 && s->nev == 0 && s->ntickers == 0 && s->npend == 0) return *n <= 239 ? *n : 240;
    if (s->nev == 0) {
      Snap a;
      if (!takeSnap(s, &a)) return 254;
      for (int i = 0; i < nh; i++) {
        if (hist[i].h != a.h || !snapEq(&a, &hist[i])) continue;
        *per = it - hgt[i]; uint64_t m = a.h; for (int j = i; j < nh; j++) if (hist[j].h < m) m = hist[j].h; *cyc = m;   /* cycle id = smallest snapshot hash of the cycle: runs that reach the same cycle (after any pre-period) share it */
        P3 d = {a.base.x - hist[i].base.x, a.base.y - hist[i].base.y, a.base.z - hist[i].base.z}; *disp = d;
        return d.x == 0 && d.y == 0 && d.z == 0 ? 251 : 250;
      }
      if (nh >= 1024) return 254;
      cuse += a.nc; tuse += a.nt; hgt[nh] = it; hist[nh++] = a;
    }
    serverTick(s, NF);
    *n = *n + 1;
  }
  return 252;
}

static int run(char k, P3 at, int *per, P3 *disp, uint64_t *cyc) {   /* at = local coords of the trigger cell */
  St *s = ST; volatile int n = 1;
  int code = setjmp(s->jb);
  if (code) return code;
  um_reset(s, WO.x - 12, WO.y - 12, WO.z - 12);
  for (int i = 0; i < NB; i++) writeCell(s, toIx(s, wp(LP[i])), LB2[i]);
  Pos q = toIx(s, wp(at));
  if (k == 'u') addAndRun(s, NF, uSimple(q, T_AIR));
  else if (k == 'f') scheduleTick(s, q, T_OBS, 2);
  else setBlock(s, NF, q, RSB, 3, 512);
  serverTick(s, NF);
  if (k == 'p') setBlock(s, NF, q, AIR, 3, 512);
  return classifyP(s, TMAX, &n, per, disp, cyc);
}

static int occ(P3 p) { for (int i = 0; i < NB; i++) if (LP[i].x == p.x && LP[i].y == p.y && LP[i].z == p.z) return 1; return 0; }

int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage: umpost tmax wox woy woz wsx wsy wsz < block sets\n"); return 2; }
  { const char *e = getenv("UMSHIFT"); if (e) sscanf(e, "%d,%d,%d", &SH[0], &SH[1], &SH[2]); }
  TMAX = atoi(argv[1]); P3 wo = {atoi(argv[2]), atoi(argv[3]), atoi(argv[4])}, ws = {atoi(argv[5]), atoi(argv[6]), atoi(argv[7])}; WO = wo; WS = ws;
  if (WS.x + 24 > BX || WS.y + 24 > BY || WS.z + 24 > BZ) { fprintf(stderr, "world box too large for BX\n"); return 2; }
  ST = calloc(1, sizeof(St)); for (long i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;
  static const int DV[6][3] = {{0, -1, 0}, {0, 1, 0}, {0, 0, -1}, {0, 0, 1}, {-1, 0, 0}, {1, 0, 0}};
  char line[8192];
  while (fgets(line, sizeof line, stdin)) {
    char *q = line; int used;
    if (sscanf(q, "%d%n", &NB, &used) != 1 || NB < 1 || NB > MAXB) { printf("ERR\n"); fflush(stdout); continue; }
    q += used; int bad = 0;
    for (int i = 0; i < NB && !bad; i++) { unsigned b; if (sscanf(q, "%d %d %d %u%n", &LP[i].x, &LP[i].y, &LP[i].z, &b, &used) != 4) bad = 1; else { LB2[i] = b; q += used; } }
    if (bad) { printf("ERR\n"); fflush(stdout); continue; }
    int mx[3] = {-99, -99, -99}; MN[0] = MN[1] = MN[2] = 99;
    for (int i = 0; i < NB; i++) { int v[3] = {LP[i].x, LP[i].y, LP[i].z}; for (int a = 0; a < 3; a++) { if (v[a] < MN[a]) MN[a] = v[a]; if (v[a] > mx[a]) mx[a] = v[a]; } }
    for (int a = 0; a < 3; a++) EX[a] = mx[a] - MN[a] + 1;
    if (EX[0] > WS.x || EX[1] > WS.y || EX[2] > WS.z) { printf("ERR\n"); fflush(stdout); continue; }
    char out[16384]; int on = 0, tried = 0, fly = 0, per; P3 d; uint64_t cy;
    for (int i = 0; i < NB; i++) {   /* updates and fires */
      if (run('u', LP[i], &per, &d, &cy) == 250) { fly++; on += snprintf(out + on, sizeof out - on, " u %d %d %d %d %d %d %d %llx", LP[i].x, LP[i].y, LP[i].z, per, d.x, d.y, d.z, (unsigned long long)cy); }
      tried++;
      if (TY(LB2[i]) == T_OBS) { tried++; if (run('f', LP[i], &per, &d, &cy) == 250) { fly++; on += snprintf(out + on, sizeof out - on, " f %d %d %d %d %d %d %d %llx", LP[i].x, LP[i].y, LP[i].z, per, d.x, d.y, d.z, (unsigned long long)cy); } }
    }
    P3 seen[6 * MAXB]; int ns = 0;   /* pulses: air cells face-adjacent to the set, each once */
    for (int i = 0; i < NB; i++) for (int e = 0; e < 6; e++) {
      P3 c = {LP[i].x + DV[e][0], LP[i].y + DV[e][1], LP[i].z + DV[e][2]};
      if (occ(c)) continue;
      int dup = 0; for (int j = 0; j < ns && !dup; j++) dup = seen[j].x == c.x && seen[j].y == c.y && seen[j].z == c.z;
      if (dup) continue; seen[ns++] = c; tried++;
      if (run('p', c, &per, &d, &cy) == 250) { fly++; on += snprintf(out + on, sizeof out - on, " p %d %d %d %d %d %d %d %llx", c.x, c.y, c.z, per, d.x, d.y, d.z, (unsigned long long)cy); }
    }
    out[on] = 0; printf("%d %d%s\n", tried, fly, out); fflush(stdout);
  }
  return 0;
}
