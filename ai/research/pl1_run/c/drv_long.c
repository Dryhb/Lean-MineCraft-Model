/* drv_long.c: one long run of a big machine on a RAW COPY of MC26.3/Core_slimestone (engine/ = that engine; the only edit:
   MAXTK / MAXEV / MAXUP made overridable, like BX..BZ / MAXBE, so capacities are set at build time; no behaviour change).
   umlong start.txt fx fy fz seconds period : places start.txt, fires the observer at (fx,fy,fz) (scheduleTick 2 gt, = umtest
   `fire` = fmdb starting_sequence `update` on an observer), runs serverTick until `seconds` of wall time, then prints the gt
   count, gt / period (period = fmdb's estimate, a decimal string, read as a double) and the average gt per second.
   Reuses drv_cases.c's block parser (its main is renamed). */
#define main umcases_main
#include "drv_cases.c"
#undef main
#include <time.h>
static double wall(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
int main(int argc, char **argv) {
  if (argc != 7) { fprintf(stderr, "usage: umlong start.txt fx fy fz seconds period\n"); return 2; }
  P3 fire = {atoi(argv[2]), atoi(argv[3]), atoi(argv[4])}; double secs = atof(argv[5]), period = strtod(argv[6], 0);
  double t0 = wall();
  ST = calloc(1, sizeof(St)); if (!ST) { fprintf(stderr, "calloc St failed\n"); return 2; }
  for (long i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;
  FILE *fp = fopen(argv[1], "r"); if (!fp) { perror(argv[1]); return 2; }
  int cap = 1 << 16, n = 0; PB *w = malloc(sizeof(PB) * cap); char l[512];
  long mn[3] = {1L << 30, 1L << 30, 1L << 30}, mx[3] = {-(1L << 30), -(1L << 30), -(1L << 30)};
  while (fgets(l, sizeof l, fp)) {
    PB e; if (!parseLine(l, &e) || isAirB(e.b)) continue;
    if (n == cap) w = realloc(w, sizeof(PB) * (cap *= 2));
    w[n++] = e; long c[3] = {e.p.x, e.p.y, e.p.z};
    for (int a = 0; a < 3; a++) { if (c[a] < mn[a]) mn[a] = c[a]; if (c[a] > mx[a]) mx[a] = c[a]; }
  }
  fclose(fp);
  NF = 100000; LOGON = 0;   /* fuel as umtest */
  St *s = ST; volatile long t = 0; volatile double ts = 0;
  int code = setjmp(s->jb);
  if (code) { printf("STOPPED code %d (%s) at gt %ld\n", code, code == 253 ? "out of scope / fuel" : "box or capacity overflow", t); goto report; }
  resetSt(s, (mn[0] + mx[0]) / 2 - BX / 2, (mn[1] + mx[1]) / 2 - BY / 2, (mn[2] + mx[2]) / 2 - BZ / 2);
  for (int i = 0; i < n; i++) { Pos q = toIx(s, w[i].p); if (cget(s, q)->bs == AIR) writeCell(s, q, w[i].b); }
  { BS b = cget(s, toIx(s, fire))->bs; if (TY(b) != T_OBS) { fprintf(stderr, "no observer at the trigger cell\n"); return 2; } }
  scheduleTick(s, toIx(s, fire), T_OBS, 2);
  printf("placed %d blocks, box %dx%dx%d, setup %.1f s; running %.0f s\n", n, BX, BY, BZ, wall() - t0, secs); fflush(stdout);
  ts = wall();
  for (;;) {
    serverTick(s, NF); t = t + 1;
    if (wall() - ts >= secs) break;
  }
report:;
  double el = ts ? wall() - ts : 0;
  printf("gt %ld\nperiod (fmdb estimate) %.6e gt\nfraction of period %.6e\nwall %.1f s\naverage %.1f gt/s\nlive cells touched %d, pending ticks %d, block entities %d\n",
         t, period, period > 0 ? t / period : 0, el, el > 0 ? t / el : 0, s->ntl, s->nticks, s->nbes);
  return 0;
}
