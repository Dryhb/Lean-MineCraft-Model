/* bench.c: ticks-per-second benchmark of the MC1.15/Core_tnt C engine (ai/engines/MC1.15/Core_tnt) on a test case.
   Reuses the case driver (drv_cases.c: readWorld / parseLine / triggers) and runs the manual run WITHOUT trace output.
   Usage: bench start.txt trigger.txt [maxTicks] [side]
     side = high (default): world placed at the high-x end of the box (10gt_e flies -x); low: at the low-x end.
   A run ends at maxTicks or when the machine leaves the box (code 254) / stops the engine (253).
   Build: see run.sh (long box in x: -DBX=4096 -DBY=32 -DBZ=32, MAXBE 2^20 as umcases: every piston move uses a new block-entity slot). */
#define main drv_cases_main
#include "../../engines/MC1.15/Core_tnt/c/drv_cases.c"
#undef main
#include <time.h>
static double wall(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: bench start.txt trigger.txt [maxTicks] [low|high]\n"); return 2; }
  long m = argc > 3 ? atol(argv[3]) : 1000000; int high = !(argc > 4 && !strcmp(argv[4], "low"));
  ST = calloc(1, sizeof(St)); if (!ST) { perror("calloc"); return 2; }
  for (long i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;   /* as drv_cases main */
  NF = 100000;
  int ni; PB *init = readWorld(argv[1], &ni);
  PB trig[256]; int nt = 0; P3 fires[256], bumps[256], pulse[256]; int nf = 0, nb = 0, np = 0;
  FILE *fp = fopen(argv[2], "r"); if (!fp) { perror(argv[2]); return 2; }
  char l[512];
  while (fgets(l, sizeof l, fp)) {
    char *q = l; while (*q == ' ' || *q == '\t') q++; q[strcspn(q, "\r\n")] = 0;
    if (!*q || *q == '#') continue; P3 p;
    if (!strncmp(q, "poke ", 5)) { if (!parseLine(q + 5, &trig[nt])) return 2; nt++; }
    else if (sscanf(q, "pulse %d %d %d", &p.x, &p.y, &p.z) == 3) { PB e = {p, RSB}; trig[nt++] = e; pulse[np++] = p; }
    else if (!strcmp(q, "noauto")) {}
    else if (sscanf(q, "fire %d %d %d", &p.x, &p.y, &p.z) == 3) fires[nf++] = p;
    else if (sscanf(q, "update %d %d %d", &p.x, &p.y, &p.z) == 3) bumps[nb++] = p;
  }
  fclose(fp);
  St *s = ST; long mn[3], mx[3]; startBounds(init, ni, trig, nt, mn, mx);
  volatile long t = 0; volatile double t0 = 0;
  int code = setjmp(s->jb);
  if (!code) {
    long ox = high ? mx[0] + MG + 1 - BX : mn[0] - MG - 1;
    resetSt(s, ox, (mn[1] + mx[1]) / 2 - BY / 2, (mn[2] + mx[2]) / 2 - BZ / 2);
    for (int i = 0; i < ni; i++) { Pos q = toIx(s, init[i].p); if (cget(s, q)->bs == AIR) writeCell(s, q, init[i].b); }
    addInitEntities(s);
    for (int i = 0; i < nt; i++) setBlock(s, NF, toIx(s, trig[i].p), trig[i].b, 3, 512);
    for (int i = 0; i < nf; i++) scheduleTick(s, toIx(s, fires[i]), T_OBS, 2);
    for (int i = 0; i < nb; i++) { Pos q = toIx(s, bumps[i]); neighborChanged(s, NF, get(s, q), q, T_AIR, 0); }
    t0 = wall();
    for (; t < m;) {
      serverTick(s, NF);
      if (t == 0) for (int i = 0; i < np; i++) setBlock(s, NF, toIx(s, pulse[i]), AIR, 3, 512);
      t = t + 1;
    }
  }
  double dt = wall() - t0;
  /* where is the machine now: bounding box of non-air cells */
  long lo = 1L << 40, hi = -(1L << 40);
  for (long x = 0; x < BX; x++) for (long y = 0; y < BY; y++) for (long z = 0; z < BZ; z++)
    if (TY(s->cell[(y * BZ + z) * BX + x].bs) != T_AIR) { if (x < lo) lo = x; if (x > hi) hi = x; }
  printf("ticks %ld  seconds %.4f  ticks/s %.0f  end %s  machine x-span in box [%ld, %ld] of %d\n",
         (long)t, dt, dt > 0 ? t / dt : 0.0, code == 0 ? "maxTicks" : code == 254 ? "254 (left the box)" : "253 (engine stop)", lo, hi, BX);
  return 0;
}
