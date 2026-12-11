/* vox_test.c: oracle test of c/engine/umvox.h against the real game (oracle/CollideCheck.java); run tests/vox_check.sh.
   vox_test gen N SEED > q.txt : random queries (shape table states, moving-piston shapes, unions, collide, joinIsNotEmpty)
   vox_test run q.txt          : answers them with umvox.h; CollideCheck answers the same file with the Java classes.
   Query lines (doubles as C hex floats, refs T:<state> / U:<id> / -):
     P id state dir extending source progressHalves noclip : U:id = moving-piston collision shape (vs_movingShape)
     U id refA refB dx dy dz       : U:id = Shapes.or(A, B.move(d)); also prints joinUnoptimized(A, B.move(d), OR)
     Q ref ox oy oz axis aabb dist : ref (moved by o unless ox = N).collide(axis, aabb, dist)
     L k (ref ox oy oz)*k axis aabb dist : Shapes.collide over the k moved shapes
     J ref ox oy oz aabb            : Shapes.joinIsNotEmpty(ref.move(o), Shapes.create(aabb), AND)
   Output: one line per query (shape dumps / raw double bits). */
#include "../c/engine/umengine.h"

static uint64_t RS;
static uint64_t rnd(void) { uint64_t z = (RS += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }
static int ri(int n) { return (int)(rnd() % (uint64_t)n); }
static double rd(void) { return (double)(rnd() >> 11) * 0x1.0p-53; }
static double ru(double a, double b) { return a + (b - a) * rd(); }

static int OUT = 1;
#define MAXU 4096
static VS *UN; static int NU;
static const VS *refShape(const char *r) {
  if (!strcmp(r, "-")) return &VS_EMPTY_SHAPE;
  if (r[0] == 'U') return &UN[atoi(r + 2)];
  for (int i = 0; i < BSH_NKEYS; i++) if (!strcmp(BSH_KEYS[i].k, r + 2)) return &BSH_SHAPES[BSH_KEYS[i].col];
  fprintf(stderr, "bad ref %s\n", r); exit(2);
}
static BS keyBS(const char *k) {   /* inverse of bsStr over the table states */
  for (int h = 0; h < VSH_CAP; h++) if (VSH[h].id >= 0 && !strcmp(BSH_KEYS[VSH[h].id].k, k)) return VSH[h].k;
  fprintf(stderr, "no BS for %s\n", k); exit(2);
}
static void bits(double d) { if (!OUT) return; union { double d; uint64_t u; } x = {d}; printf("%016llx", (unsigned long long)x.u); }
static void dump(const VS *s) {
  if (!OUT) return;
  if (s->kind == VS_EMPTY) { printf("E"); return; }
  printf("%c%d %d %d %d", s->kind == VS_CUBE ? 'C' : 'A', s->block, s->n[0], s->n[1], s->n[2]);
  for (int a = 0; a < 3; a++) { printf(" %c", s->cpr[a] ? 'c' : 'l'); for (int i = 0; i <= s->n[a]; i++) { printf(i ? "," : ":"); bits(s->c[a][i]); } }
  printf(" m");
  for (int i = 0; i < s->n[0] * s->n[1]; i++) printf(" %x", s->m[i]);
}

#include <stdarg.h>
static void emit(const char *fmt, ...);
/* ------------------------------------------------------------------ generator */
static int NPU = 400;
static int NUG;   /* unions generated so far */
static void pref(char *o) {   /* random shape ref */
  int k = ri(10);
  if (k < 6 || NUG == 0) sprintf(o, "T:%s", BSH_KEYS[ri(BSH_NKEYS)].k);
  else if (k < 9) sprintf(o, "U:%d", ri(NUG));
  else sprintf(o, "-");
}
static double roff(void) {   /* union offsets */
  switch (ri(7)) {
  case 0: return 0.0;
  case 1: return -0.0;
  case 2: return (ri(49) - 24) / 16.0;
  case 3: return (ri(9) - 4) / 2.0;
  case 4: return ru(-2, 2);
  case 5: return (ri(25) - 12) / 8.0 + (ri(2) ? 1e-7 : -3e-8);
  default: return ri(5) - 2;
  }
}
static double eps(void) {
  static const double E[] = {0, 1e-7, -1e-7, 5e-8, -5e-8, 2e-7, -2e-7, 0x1p-52, -0x1p-52, 1.0000001e-7, -9.999999e-8};
  return E[ri(sizeof E / sizeof *E)];
}
static void genQ(int kind) {
  /* shape + move */
  int nsh = kind == 'L' ? 1 + ri(4) : 1;
  double o0[3] = {0, 0, 0}; int moved0 = 0;
  const VS *s0 = 0;
  char refs[4][160]; double offs[4][3]; int mv[4];
  for (int j = 0; j < nsh; j++) {
    int k = ri(10);
    if (k < 6 || NUG == 0) snprintf(refs[j], 160, "T:%s", BSH_KEYS[ri(BSH_NKEYS)].k);
    else if (k < 9) snprintf(refs[j], 160, "U:%d", ri(NUG));
    else snprintf(refs[j], 160, "-");
    mv[j] = kind == 'J' || kind == 'L' || ri(2);
    for (int a = 0; a < 3; a++) offs[j][a] = !mv[j] ? 0 : ri(8) == 0 ? ru(-50, 50) : ri(8) == 0 ? 0 : (double)(ri(601) - 300) + (j > 0 ? (ri(3) - 1) : 0);
  }
  s0 = refShape(refs[0]); moved0 = mv[0]; memcpy(o0, offs[0], sizeof o0);
  /* aabb */
  double sz[3];
  switch (ri(5)) {
  case 0: sz[0] = sz[1] = sz[2] = 0.98; break;
  case 1: sz[0] = sz[2] = 0.98; sz[1] = 0.7; break;
  case 2: sz[0] = sz[2] = 0.98; sz[1] = 0.98; break;
  case 3: sz[0] = sz[2] = 0.6; sz[1] = 1.8; break;
  default: for (int a = 0; a < 3; a++) sz[a] = ru(0.05, 2.0);
  }
  double lo[3], hi[3];
  for (int a = 0; a < 3; a++) {
    double base = o0[a];
    lo[a] = ri(3) ? base + ru(-0.5 - sz[a], 1.5) : base + ru(-1.5 - sz[a], 2.0);
    if (s0->kind != VS_EMPTY && ri(2) == 0) {   /* snap min or max to a shape coordinate (+ eps) */
      double c = s0->c[a][ri(s0->n[a] + 1)] + (moved0 ? o0[a] : 0) + eps();
      if (ri(2)) lo[a] = c; else lo[a] = c - sz[a];
    }
    hi[a] = lo[a] + sz[a];
    if (ri(6) == 0) hi[a] = lo[a] + sz[a] + eps();
  }
  int axis = ri(3);
  double d;
  switch (ri(8)) {
  case 0: { static const double T[] = {1e-7, -1e-7, 9.99e-8, -9.99e-8, 1.0000001e-7, -1.0000001e-7, 0.0, -0.0, 0x1p-30, -0x1p-30};
            d = T[ri(10)]; break; }
  case 1: case 2: if (s0->kind != VS_EMPTY) {   /* exact gap to a shape coordinate (+ eps) */
            double c = s0->c[axis][ri(s0->n[axis] + 1)] + (moved0 ? o0[axis] : 0);
            d = (ri(2) ? c - hi[axis] : c - lo[axis]) + eps(); break; }
          /* fallthrough */
  case 3: d = -0.04 * (1 + ri(20)) * 0.98; break;
  default: d = ru(-2.5, 2.5);
  }
  if (kind == 'Q') {
    printf("Q %s ", refs[0]);
    if (moved0) printf("%a %a %a", o0[0], o0[1], o0[2]); else printf("N 0 0");
    printf(" %d %a %a %a %a %a %a %a\n", axis, lo[0], lo[1], lo[2], hi[0], hi[1], hi[2], d);
  } else if (kind == 'L') {
    printf("L %d", nsh);
    for (int j = 0; j < nsh; j++) printf(" %s %a %a %a", refs[j], offs[j][0], offs[j][1], offs[j][2]);
    printf(" %d %a %a %a %a %a %a %a\n", axis, lo[0], lo[1], lo[2], hi[0], hi[1], hi[2], d);
  } else {
    printf("J %s %a %a %a %a %a %a %a %a %a\n", refs[0], o0[0], o0[1], o0[2], lo[0], lo[1], lo[2], hi[0], hi[1], hi[2]);
  }
}
static void gen(int n) {
  if (!VSH_INIT) vsh_init();
  /* moving-piston shapes, as the engine builds them */
  for (int i = 0; i < NPU; i++) {
    int dir = ri(6), ext = ri(2), src = ri(3) == 0, prog = ri(3), noclip = ri(5) == 0 ? (ri(2) ? dir : dir ^ 1) : -1;
    const char *k;
    if (src) { char b[128]; bsStr(PISTON(ri(2), dir, ri(2)), b); k = BSH_KEYS[vsh_find(keyBS(b))].k; }
    else do k = BSH_KEYS[ri(BSH_NKEYS)].k; while (!strcmp(k, "tnt[unstable=true]"));   /* Core_tnt: no packed BS for unstable TNT */
    emit("P %d %s %d %d %d %d %d\n", NUG, k, dir, ext, src, prog, noclip); NUG++;
  }
  for (int i = 0; i < NPU; i++) {
    char ra[160], rb[160]; pref(ra); pref(rb);
    double o[3]; int sameAxis = ri(2);
    for (int a = 0; a < 3; a++) o[a] = sameAxis && a != 1 ? (ri(2) ? 0.0 : -0.0) : roff();
    emit("U %d %s %s %a %a %a\n", NUG, ra, rb, o[0], o[1], o[2]);
    NUG++;
  }
  for (int i = 0; i < n; i++) { int k = ri(20); genQ(k < 16 ? 'Q' : k < 18 ? 'L' : 'J'); }
}

/* ------------------------------------------------------------------ runner */
static AABB rdAabb(char **t) { double v[6]; for (int i = 0; i < 6; i++) v[i] = strtod(t[i], 0); return aabb(v[0], v[1], v[2], v[3], v[4], v[5]); }
#define printf(...) (OUT ? printf(__VA_ARGS__) : 0)
static void proc(char *line) {
  {
    char *t[64]; int nt = 0;
    for (char *p = strtok(line, " \n"); p && nt < 64; p = strtok(0, " \n")) t[nt++] = p;
    if (!nt) return;
    if (t[0][0] == 'P') {
      int id = atoi(t[1]); BS b = keyBS(t[2]);
      if (vs_movingShape(b, atoi(t[3]), atoi(t[4]), atoi(t[5]), atoi(t[6]), atoi(t[7]), &UN[id])) { printf("P %d OVF\n", id); return; }
      NU = id + 1; printf("P %d ", id); dump(&UN[id]); printf("\n");
    } else if (t[0][0] == 'U') {
      int id = atoi(t[1]); const VS *a = refShape(t[2]), *b = refShape(t[3]);
      double o[3] = {strtod(t[4], 0), strtod(t[5], 0), strtod(t[6], 0)};
      VS mvd, un;
      vs_move(b, o[0], o[1], o[2], &mvd);
      int e1 = vs_or(a, &mvd, &UN[id]), e2 = vs_joinUnoptimized(a, 0, &mvd, 0, OP_OR, &un);
      if (e1 || e2) { printf("U %d OVF\n", id); vs_setEmpty(&UN[id]); return; }
      printf("U %d ", id); dump(&UN[id]); printf(" | "); dump(&un); printf("\n");
    } else if (t[0][0] == 'Q') {
      const VS *s = refShape(t[1]); double o[3] = {0, 0, 0}; int mv = strcmp(t[2], "N") != 0;
      if (mv) for (int a = 0; a < 3; a++) o[a] = strtod(t[2 + a], 0);
      AABB b = rdAabb(t + 6);
      printf("Q "); bits(vs_collide(s, mv ? o : 0, atoi(t[5]), &b, strtod(t[12], 0))); printf("\n");
    } else if (t[0][0] == 'L') {
      int k = atoi(t[1]); const VS *sh[8]; double oo[8][3]; const double *op[8];
      for (int j = 0; j < k; j++) { sh[j] = refShape(t[2 + 4 * j]); for (int a = 0; a < 3; a++) oo[j][a] = strtod(t[3 + 4 * j + a], 0); op[j] = oo[j]; }
      int q = 2 + 4 * k; AABB b = rdAabb(t + q + 1);
      printf("L "); bits(vs_collideList(sh, op, k, atoi(t[q]), &b, strtod(t[q + 7], 0))); printf("\n");
    } else if (t[0][0] == 'J') {
      const VS *s = refShape(t[1]); double o[3] = {strtod(t[2], 0), strtod(t[3], 0), strtod(t[4], 0)};
      AABB b = rdAabb(t + 5); VS e;
      vs_create(b.lo[0], b.lo[1], b.lo[2], b.hi[0], b.hi[1], b.hi[2], &e);
      printf("J %d\n", vs_joinIsNotEmpty(s, o, &e, 0, OP_AND));
    }
  }
}
#undef printf
static void run(const char *fn) {
  if (!VSH_INIT) vsh_init();
  FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(2); }
  char line[8192];
  while (fgets(line, sizeof line, f)) proc(line);
}
static void emit(const char *fmt, ...) {   /* gen: print a P / U line and compute it (silently) */
  char b[1024]; va_list ap; va_start(ap, fmt); vsnprintf(b, sizeof b, fmt, ap); va_end(ap);
  fputs(b, stdout); OUT = 0; proc(b); OUT = 1;
}
int main(int argc, char **argv) {
  UN = calloc(MAXU, sizeof(VS));
  if (argc >= 4 && !strcmp(argv[1], "gen")) { RS = strtoull(argv[3], 0, 10); if (argc > 4) NPU = atoi(argv[4]); gen(atoi(argv[2])); return 0; }
  if (argc >= 3 && !strcmp(argv[1], "run")) { run(argv[2]); return 0; }
  fprintf(stderr, "usage: vox_test gen N SEED | run FILE\n"); return 2;
}
