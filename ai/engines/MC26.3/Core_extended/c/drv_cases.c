/* drv_cases.c: TEST-CASE driver (= ai/lean/UM/TestMain.lean `umtest`) on engine/umengine.h + engine/umrun.h.
   umcases start.txt trigger.txt maxTicks : traces like umtest (used by check_cases.py; build with a big box).
   Also: umcases --classify start.txt trigger.txt tmax : one line "code gt" = the run layer's outcome of the manual run. */
#include "engine/umrun.h"
static St *ST;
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
    for (int j = 0; j < 5; j++) if (!strcmp(in, ISTR[j])) i = j;
    if (i < 0) { fprintf(stderr, "UNSUPPORTED instrument %s (prototype keeps harp/basedrum/hat/bass only)\n", in); exit(3); }
    b = NOTE(i, atoi(G("note")), BB("powered"));
  }
  else if (!strcmp(name, "redstone_lamp")) b = LAMP(BB("lit"));
  else if (!strcmp(name, "piston")) b = PISTON(BB("sticky"), DD(), BB("extended"));
  else if (!strcmp(name, "piston_head")) b = HEAD(BB("sticky"), DD(), BB("short"));
  else if (!strcmp(name, "iron_trapdoor")) b = TRAP(DD(), !strcmp(G("half"), "top"), BB("open"), BB("powered"));
  /* Core_extended blocks (waterlogged is always false: no fluids, C5) */
  else if (!strcmp(name, "sand")) b = FSAND;
  else if (!strcmp(name, "anvil")) b = ANVIL(DD());
  else if (!strcmp(name, "oak_slab")) { int t = -1; for (int j = 0; j < 3; j++) if (!strcmp(G("type"), SLSTR[j])) t = j;
    if (t < 0) { fprintf(stderr, "bad slab type\n"); exit(2); } b = SLAB(t); }
  else if (!strcmp(name, "oak_fence_gate")) b = GATE(DD(), BB("open"), BB("powered"), BB("in_wall"));
  else if (!strcmp(name, "cobblestone_wall")) {
    int v[4]; const char *k[4] = {"north", "east", "south", "west"};
    for (int j = 0; j < 4; j++) { v[j] = -1; for (int q = 0; q < 3; q++) if (!strcmp(G(k[j]), WSSTR[q])) v[j] = q;
      if (v[j] < 0) { fprintf(stderr, "bad wall side\n"); exit(2); } }
    b = WALL(BB("up"), v[0], v[1], v[2], v[3]);
  }
  else if (!strcmp(name, "rail") || !strcmp(name, "powered_rail") || !strcmp(name, "activator_rail") || !strcmp(name, "detector_rail")) {
    int t = !strcmp(name, "rail") ? T_RAIL : !strcmp(name, "powered_rail") ? T_PRAIL : !strcmp(name, "activator_rail") ? T_ARAIL : T_DRAIL;
    int sh = -1; for (int j = 0; j < (t == T_RAIL ? 10 : 6); j++) if (!strcmp(G("shape"), RSSTR[j])) sh = j;
    if (sh < 0) { fprintf(stderr, "bad rail shape\n"); exit(2); }
    b = RAILB(t, sh, t == T_RAIL ? 0 : BB("powered"));
  }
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
/* outcome of the manual run of a test case with the run layer (um_classify): checks that drivers agree with traces */
static int classifyMain(const char *sf, const char *tf, int tmax) {
  NF = 64;   /* like umbrute: fuel of the brute-force searches */
  int ni; PB *init = readWorld(sf, &ni);
  P3 bumps[256], pulse[256]; PB trig[256]; int nb = 0, np = 0, nt = 0;
  FILE *fp = fopen(tf, "r"); if (!fp) { perror(tf); return 2; }
  char l[512];
  while (fgets(l, sizeof l, fp)) {
    char *q = l; q[strcspn(q, "\r\n")] = 0; P3 p;
    if (sscanf(q, "update %d %d %d", &p.x, &p.y, &p.z) == 3) bumps[nb++] = p;
    else if (sscanf(q, "pulse %d %d %d", &p.x, &p.y, &p.z) == 3) { PB e = {p, RSB}; trig[nt++] = e; pulse[np++] = p; }
    else if (!strncmp(q, "poke ", 5)) { if (!parseLine(q + 5, &trig[nt])) return 2; nt++; }
  }
  fclose(fp);
  long mn[3] = {1L << 30, 1L << 30, 1L << 30}, mx[3] = {-(1L << 30), -(1L << 30), -(1L << 30)};
  for (int i = 0; i < ni; i++) { long c[3] = {init[i].p.x, init[i].p.y, init[i].p.z};
    for (int a = 0; a < 3; a++) { if (c[a] < mn[a]) mn[a] = c[a]; if (c[a] > mx[a]) mx[a] = c[a]; } }
  St *s = ST; volatile int n = 1;
  int code = setjmp(s->jb);
  if (!code) {
    um_reset(s, (mn[0] + mx[0]) / 2 - BX / 2, (mn[1] + mx[1]) / 2 - BY / 2, (mn[2] + mx[2]) / 2 - BZ / 2);
    for (int i = 0; i < ni; i++) { Pos q = toIx(s, init[i].p); if (cget(s, q)->bs == AIR) writeCell(s, q, init[i].b); }
    for (int i = 0; i < nt; i++) setBlock(s, NF, toIx(s, trig[i].p), trig[i].b, 3, 512);
    for (int i = 0; i < nb; i++) addAndRun(s, NF, uSimple(toIx(s, bumps[i]), T_AIR));
    serverTick(s, NF);
    for (int i = 0; i < np; i++) setBlock(s, NF, toIx(s, pulse[i]), AIR, 3, 512);
    code = um_classify(s, tmax, &n, 0, 0);
  }
  printf("%d %d\n", code, n);
  return 0;
}
int main(int argc, char **argv) {
  ST = calloc(1, sizeof(St));
  for (long i = 0; i < NCELL; i++) ST->cell[i] = AIRCELL;
  if (argc == 5 && !strcmp(argv[1], "T")) { argv++; argc--; }   /* umflat-compatible: umcases T start trigger m */
  if (argc == 5 && !strcmp(argv[1], "--classify")) return classifyMain(argv[2], argv[3], atoi(argv[4]));
  if (argc != 4) { fprintf(stderr, "usage: umcases start.txt trigger.txt maxTicks | umcases --classify start.txt trigger.txt tmax\n"); return 2; }
  return genericMain(argv[1], argv[2], atoi(argv[3]));
}
