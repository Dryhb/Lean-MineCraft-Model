/* ent_test.c: C side of the ENTITY ORACLE check (c/engine/ument.h vs oracle/EntSim.java, real 26.3 classes).
   ent_test gen N SEED > scen.txt   : N random scenarios (static world near the origin, moving-piston block entities,
                                       falling-block entities with random positions / velocities, then T / K steps)
   ent_test run scen.txt            : answers them with the C engine, same output format as EntSim
   ent_test pure                    : hasLargeCollisionShape + toAabbs per table state (compare with `EntSim pure`)
   Scenario format: S name | B x y z key | P x y z movedKey dir ext src progressHalves | E xh yh zh vxh vyh vzh key (hex
   double bits) | T k (k entity ticks WITHOUT the FallingBlockEntity landing branch: the oracle's level is not a ServerLevel)
   | K (gameTime++, then for each P with progress < 1: moveCollidedEntities + moveStuckEntities, progress += 0.5).
   Output per step: entity lines `e i x y z vx vy vz onGround fallDistance hColl vColl removed` (raw double bits). */
#define BX 48
#define BY 48
#define BZ 48
#define UMENT_COV
#define UM_FAKELEVEL   /* detector rails: setBlock stores the state only (like the oracle's fake level) */
#include "../c/engine/umrun.h"
#include <stdarg.h>

static St *S;
static BS keyBS(const char *k) {
  if (!VSH_INIT) vsh_init();
  for (int h = 0; h < VSH_CAP; h++) if (VSH[h].id >= 0 && !strcmp(BSH_KEYS[VSH[h].id].k, k)) return VSH[h].k;
  fprintf(stderr, "unknown key %s\n", k); exit(2);
}
static double hx(const char *t) { uint64_t u = strtoull(t, 0, 16); double d; memcpy(&d, &u, 8); return d; }
static uint64_t bitsOf(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static void dumpE(int i, Ent *e) {
  printf("e %d %016llx %016llx %016llx %016llx %016llx %016llx %d %016llx %d%d %d\n", i, (unsigned long long)bitsOf(e->p[0]),
         (unsigned long long)bitsOf(e->p[1]), (unsigned long long)bitsOf(e->p[2]), (unsigned long long)bitsOf(e->v[0]),
         (unsigned long long)bitsOf(e->v[1]), (unsigned long long)bitsOf(e->v[2]), e->onGround, (unsigned long long)bitsOf(e->fallDistance),
         e->hColl, e->vColl, e->removed);
}
static int DETS[256][3], NDET;
static const char *CTN[] = {"", "", "minecart", "chest_minecart", "hopper_minecart", "furnace_minecart"};
static void dumpAll(void) {
  for (int i = 0; i < S->nent; i++) {
    Ent *e = &S->ents[i]; dumpE(i, e);
    if (!isCart(e)) continue;
    uint32_t yb; memcpy(&yb, &e->yRot, 4);
    printf("c %d %08x %d", i, yb, e->flipped);
    if (e->type == ET_HOPPER_MC) printf(" en %d", e->enabled);
    if (e->type == ET_FURNACE_MC) printf(" fuel %d %016llx %016llx %016llx", e->fuel, (unsigned long long)bitsOf(e->push[0]), (unsigned long long)bitsOf(e->push[1]), (unsigned long long)bitsOf(e->push[2]));
    if (mcSize(e)) {
      printf(" sig %d ", mcSignal(e));
      for (int j = 0; j < mcSize(e); j++) { if (j) printf(","); if (e->invCnt[j]) printf("%s*%d", ITEMS[e->invKind[j]].name, e->invCnt[j]); }
    }
    printf("\n");
  }
  for (int i = 0; i < S->nent; i++) if (S->ents[i].type == ET_TNT) printf("n %d %d\n", i, S->ents[i].fuse);   /* Core_tnt */
  if (NDET) { printf("r"); for (int i = 0; i < NDET; i++) printf(" %d", (int)B1(entBS(S, DETS[i][0], DETS[i][1], DETS[i][2]))); printf("\n"); }
}
/* FallingBlockEntity.tick as on a non-server level (the oracle's): no landing branch */
static void tickNoServer(St *s, Ent *e) {
  e->time++;
  e->v[0] = e->v[0] + 0.0; e->v[1] = e->v[1] + -0.04; e->v[2] = e->v[2] + 0.0;
  double v[3] = {e->v[0], e->v[1], e->v[2]};
  entMove(s, e, 0, v);
  applyEffectsFromBlocks(s, e);
  double dr = (double)0.98f;
  e->v[0] = e->v[0] * dr; e->v[1] = e->v[1] * dr; e->v[2] = e->v[2] * dr;
}
static int run(const char *f) {
  FILE *fp = fopen(f, "r"); if (!fp) { perror(f); return 2; }
  char l[1024]; int bes[64], nb = 0; int dead = 0, srv = 0;
  volatile int code = 0;
  while (fgets(l, sizeof l, fp)) {
    char *t[24]; int k = 0; char *sv;
    char cp[1024]; strcpy(cp, l);
    for (char *x = strtok_r(cp, " \n", &sv); x && k < 24; x = strtok_r(0, " \n", &sv)) t[k++] = x;
    if (!k) continue;
    if (!strcmp(t[0], "S")) {
      fputs(l, stdout); nb = 0; dead = 0; srv = 0; NDET = 0;
      resetSt(S, -16, -16, -16); S->gameTime = 1;
      continue;
    }
    if (dead) continue;
    code = setjmp(S->jb);
    if (code) { printf("x %d\n", code); dead = 1; continue; }
    if (!strcmp(t[0], "L")) srv = 1;
    else if (!strcmp(t[0], "B")) {
      BS b = keyBS(t[4]);
      writeCell(S, toIx(S, (P3){atoi(t[1]), atoi(t[2]), atoi(t[3])}), b);
      if (TY(b) == T_DRAIL && NDET < 256) { DETS[NDET][0] = atoi(t[1]); DETS[NDET][1] = atoi(t[2]); DETS[NDET][2] = atoi(t[3]); NDET++; }
    }
    else if (!strcmp(t[0], "C")) {   /* C type x y z vx vy vz yRotBits flipped onGround enabled fuel px py pz slots */
      int ty = 0; for (int j = ET_MINECART; j <= ET_FURNACE_MC; j++) if (!strcmp(CTN[j], t[1])) ty = j;
      Ent *e = entNew(S, ty);
      entSetPos(S, e, hx(t[2]), hx(t[3]), hx(t[4])); memcpy(e->old, e->p, sizeof e->old);
      e->v[0] = hx(t[5]); e->v[1] = hx(t[6]); e->v[2] = hx(t[7]);
      uint32_t yb = (uint32_t)strtoul(t[8], 0, 16); memcpy(&e->yRot, &yb, 4);
      e->flipped = (uint8_t)atoi(t[9]); e->onGround = (uint8_t)atoi(t[10]); e->enabled = (uint8_t)atoi(t[11]); e->fuel = atoi(t[12]);
      e->push[0] = hx(t[13]); e->push[1] = hx(t[14]); e->push[2] = hx(t[15]);
      if (strcmp(t[16], "-")) {
        char buf[1024]; strcpy(buf, t[16]); int sl = 0;
        for (char *p = buf; ; sl++) {
          char *c = strchr(p, ','); if (c) *c = 0;
          if (*p) { char *st = strchr(p, '*'); *st = 0; for (int j = 1; j < NITEMS; j++) if (!strcmp(ITEMS[j].name, p)) e->invKind[sl] = (uint8_t)j; e->invCnt[sl] = (uint8_t)atoi(st + 1); }
          if (!c) break;
          p = c + 1;
        }
      }
      entAdd(S, e);
    }
    else if (!strcmp(t[0], "P")) {
      Pos p = toIx(S, (P3){atoi(t[1]), atoi(t[2]), atoi(t[3])}); int dir = atoi(t[5]);
      writeCell(S, p, MOVING(0, dir));
      int id = newBE(S, p, MOVING(0, dir), keyBS(t[4]), dir, atoi(t[6]), atoi(t[7]));
      setBlockEntity(S, id);
      S->bes[id].progress = S->bes[id].progressO = (uint8_t)atoi(t[8]);
      bes[nb++] = id;
    } else if (!strcmp(t[0], "N")) {   /* Core_tnt: PrimedTnt with explicit state: N xh yh zh vxh vyh vzh fuse */
      Ent *e = entNew(S, ET_TNT);
      entSetPos(S, e, hx(t[1]), hx(t[2]), hx(t[3]));
      e->v[0] = hx(t[4]); e->v[1] = hx(t[5]); e->v[2] = hx(t[6]); memcpy(e->old, e->p, sizeof e->old); e->fuse = atoi(t[7]);
      entAdd(S, e);
    } else if (!strcmp(t[0], "Q")) {   /* Core_tnt: TntBlock.prime at block x y z (random nextDouble := 0 on both sides) */
      tntPrime(S, 100000, toIx(S, (P3){atoi(t[1]), atoi(t[2]), atoi(t[3])}));
    } else if (!strcmp(t[0], "E")) {
      Ent *e = entNew(S, ET_FALLING); e->bs = keyBS(t[7]);
      entSetPos(S, e, hx(t[1]), hx(t[2]), hx(t[3]));
      e->v[0] = hx(t[4]); e->v[1] = hx(t[5]); e->v[2] = hx(t[6]); memcpy(e->old, e->p, sizeof e->old);
      if (TY(e->bs) == T_ANVIL) { e->hurt = 1; e->fdPer = 2.0f; e->fdMax = 40; }
      entAdd(S, e);
    } else if (!strcmp(t[0], "T")) {
      int n = atoi(t[1]);
      for (int it = 0; it < n; it++) {
        S->gameTime++;
        if (srv) entityPhase(S, 100000);   /* server level: the real entity phase (minecarts) */
        else for (int i = 0; i < S->nent; i++) { Ent *e = &S->ents[i]; if (e->removed) continue; memcpy(e->old, e->p, sizeof e->old); e->tickCount++; tickNoServer(S, e); }
        printf("t %d\n", it); dumpAll();
      }
    } else if (!strcmp(t[0], "K")) {
      S->gameTime++;
      for (int j = 0; j < nb; j++) {
        BE *be = &S->bes[bes[j]];
        if (be->progress >= 2) continue;
        pistonEntities(S, 100000, bes[j], (float)be->progress * 0.5f + 0.5f);
        be->progress++;
      }
      printf("k\n"); dumpAll();
    }
  }
  fclose(fp);
  return 0;
}
/* ------------------------------------------------------------------ generator */
static uint64_t RS; static int CARTS = 0;   /* percentage of minecart scenarios (env ENT_CARTS, default 0 = steps 3-4 mix) */
static uint32_t rnd(void) { RS ^= RS << 13; RS ^= RS >> 7; RS ^= RS << 17; return (uint32_t)(RS >> 16); }
static int ri(int n) { return (int)(rnd() % (uint32_t)n); }
static double rd(void) { return (rnd() & 0xFFFFFF) / (double)0x1000000; }
static void phex(double d) { printf(" %016llx", (unsigned long long)bitsOf(d)); }
static double rcoord(int lo, int hi) {   /* mix of grid-aligned, half, slightly-off and random values */
  int c = lo + ri(hi - lo); switch (ri(5)) { case 0: return c; case 1: return c + 0.5; case 2: return c + 0.49; case 3: return c + 1e-7 * (ri(3) - 1); default: return c + rd(); } }
static double rvel(void) { switch (ri(6)) { case 0: case 1: return 0.0; case 2: return (rd() - 0.5) * 1.2; case 3: return -0.04 * ri(30); case 4: return (ri(5) - 2) * 0.5; default: return (rd() - 0.5) * 0.2; } }
/* minecart scenario (server fake level): floor, rail lines (all rail types, slopes with supports, curves), stray rails,
   obstacles, conductors, moving-piston BEs, 1-4 carts of all types (inventories, fuel / push, yRot / flipped), stacked carts */
static void genCart(void) {
  static const char *SHN[10] = {"north_south", "east_west", "ascending_east", "ascending_west", "ascending_north", "ascending_south", "south_east", "south_west", "north_west", "north_east"};
  static char W[20][20][20]; memset(W, 0, sizeof W);   /* 1 = solid, 2 = rail */
  static char WK[20][20][20][96];
  static int RX[400][3]; int nr = 0;
#define PUT(x, y, z, k, kind) do { if ((x) >= 0 && (x) < 20 && (y) >= 0 && (y) < 20 && (z) >= 0 && (z) < 20 && !W[x][y][z]) { W[x][y][z] = (kind); strcpy(WK[x][y][z], k); } } while (0)
  printf("L\n");
  if (ri(5)) for (int x = 0; x < 16; x++) for (int z = 0; z < 16; z++) { const char *fk = ri(12) ? "sandstone" : ri(2) ? "slime_block" : "honey_block"; PUT(x, 0, z, fk, 1); }
  int nl = ri(5);
  for (int l = 0; l < nl; l++) {
    int ax = ri(2), sg = ri(2) ? 1 : -1, x = 2 + ri(12), y = 1, z = 2 + ri(12), len = 3 + ri(10);
    for (int i = 0; i < len; i++) {
      if (x < 1 || x > 14 || z < 1 || z > 14 || y > 6) break;
      int t = ri(10); const char *tn = t < 5 ? "rail" : t < 7 ? "powered_rail" : t < 8 ? "activator_rail" : "detector_rail";
      int sh = ax ? 0 : 1, up = 0, dn = 0;
      int r = ri(8);
      if (r == 0 && i + 1 < len) { up = 1; sh = ax ? (sg > 0 ? 5 : 4) : (sg > 0 ? 2 : 3); }
      else if (r == 1 && y > 1 && i + 1 < len) { dn = 1; sh = ax ? (sg > 0 ? 4 : 5) : (sg > 0 ? 3 : 2); }
      else if (r == 2 && t < 5) sh = 6 + ri(4);
      char k[96];
      if (t < 5) sprintf(k, "rail[shape=%s]", SHN[sh]); else sprintf(k, "%s[powered=%s,shape=%s]", tn, ri(2) ? "true" : "false", SHN[sh > 5 ? (ax ? 0 : 1) : sh]);
      int ry = dn ? y - 1 : y;
      if (ry >= 1 && !W[x][ry][z]) { PUT(x, ry, z, k, 2); if (nr < 400) { RX[nr][0] = x; RX[nr][1] = ry; RX[nr][2] = z; nr++; } for (int yy = 0; yy < ry; yy++) PUT(x, yy, z, "sandstone", 1); }
      if (up) y++;
      if (dn) y--;
      if (ax) z += sg; else x += sg;
      if (i + 1 == len && ri(2) && x >= 0 && z >= 0) PUT(x, y, z, "sandstone", 1);   /* conductor / buffer at the line end */
      if (ri(10) == 0 && x >= 0 && z >= 0) {   /* a conductor (or an obstacle) beside the line */
        int cx = x + (ax ? (ri(2) ? 1 : -1) : 0), cz = z + (ax ? 0 : (ri(2) ? 1 : -1));
        const char *ck = ri(2) ? "sandstone" : "note_block[instrument=harp,note=0,powered=false]";
        PUT(cx, y, cz, ck, 1);
      }
    }
  }
  int ns = ri(6);
  for (int i = 0; i < ns; i++) {   /* stray rails with any shape */
    int x = 1 + ri(14), y = 1 + ri(3), z = 1 + ri(14), t = ri(4), sh = t ? ri(6) : ri(10); char k[96];
    if (!t) sprintf(k, "rail[shape=%s]", SHN[sh]);
    else sprintf(k, "%s[powered=%s,shape=%s]", t == 1 ? "powered_rail" : t == 2 ? "activator_rail" : "detector_rail", ri(2) ? "true" : "false", SHN[sh]);
    if (!W[x][y][z]) { PUT(x, y, z, k, 2); if (nr < 400) { RX[nr][0] = x; RX[nr][1] = y; RX[nr][2] = z; nr++; } }
  }
  int nob = ri(8);
  for (int i = 0; i < nob; i++) {
    int x = 1 + ri(14), y = 1 + ri(4), z = 1 + ri(14);
    const char *ob[] = {"sandstone", "oak_slab[type=bottom]", "oak_slab[type=top]", "slime_block", "honey_block", "glass",
                        "cobblestone_wall[east=none,north=none,south=none,up=true,west=none]", "redstone_block"};
    const char *ok = ob[ri(8)]; PUT(x, y, z, ok, 1);
  }
  for (int x = 0; x < 20; x++) for (int y = 0; y < 20; y++) for (int z = 0; z < 20; z++) if (W[x][y][z]) printf("B %d %d %d %s\n", x, y, z, WK[x][y][z]);
  int npp = 0;
  for (int pk = 0; nr && pk < 3 && ri(3) == 0; pk++) {   /* moving blocks next to rail cells, moving towards them */
    int a = ri(nr), d = 2 + ri(4), x = RX[a][0] - DSTEP[d][0], y = RX[a][1], z = RX[a][2] - DSTEP[d][2];
    if (x >= 0 && z >= 0 && x < 20 && z < 20 && !W[x][y][z]) { W[x][y][z] = 1;
      const char *mv[] = {"sandstone", "slime_block", "honey_block", "oak_slab[type=bottom]"};
      printf("P %d %d %d %s %d 1 0 %d\n", x, y, z, mv[ri(4)], d, ri(2)); npp++;
    }
  }
  int nc = 1 + ri(4);
  const char *CT[4] = {"minecart", "chest_minecart", "hopper_minecart", "furnace_minecart"};
  double lx = 0, ly = 0, lz = 0; int lt = -1;
  for (int i = 0; i < nc; i++) {
    int ty = ri(4); double x, y, z;
    if (lt == 2 && ri(2)) { ty = ri(2) ? 1 : 2; x = lx + (ri(3) ? 0.0 : rd() * 0.6 - 0.3); y = ly + 1.0 + (ri(2) ? 0.0 : rd() * 0.5); z = lz + (ri(3) ? 0.0 : rd() * 0.6 - 0.3); }   /* stacked over a hopper */
    else if (nr && ri(4)) {
      int a = ri(nr);
      if (ri(3) == 0) for (int t = 0; t < 8; t++) { int b = ri(nr); if (strstr(WK[RX[b][0]][RX[b][1]][RX[b][2]], "powered_rail")) { a = b; break; } } x = RX[a][0] + 0.5; y = RX[a][1] + (ri(3) ? 0.0625 : ri(2) ? 0.0 : 0.5 + rd()); z = RX[a][2] + 0.5;
      if (ri(4) == 0) {   /* a moving block pushing into this cart's cell (any direction incl. up / down) */
        int d = ri(6), px = RX[a][0] - DSTEP[d][0], py = RX[a][1] - DSTEP[d][1], pz = RX[a][2] - DSTEP[d][2];
        if (px >= 0 && py >= 0 && pz >= 0 && px < 20 && py < 20 && pz < 20 && !W[px][py][pz]) {
          const char *mv[] = {"sandstone", "slime_block", "honey_block", "oak_slab[type=bottom]", "glass"};
          W[px][py][pz] = 1; printf("P %d %d %d %s %d 1 0 %d\n", px, py, pz, mv[ri(5)], d, ri(2)); npp++;
        }
      }
      if (ri(3) == 0) { x += rd() - 0.5; z += rd() - 0.5; }
    } else { x = 1 + rd() * 14; y = 1 + rd() * 4; z = 1 + rd() * 14; }
    double v[3] = {0, 0, 0};
    switch (ri(5)) { case 0: break; case 1: v[0] = (rd() - 0.5) * 1.6; break; case 2: v[2] = (rd() - 0.5) * 1.6; break;
                     case 3: v[0] = (rd() - 0.5) * 0.4; v[2] = (rd() - 0.5) * 0.4; v[1] = (rd() - 0.5) * 0.2; break; default: v[ri(2) * 2] = ri(2) ? 0.4 : -0.4; }
    float yr; switch (ri(5)) { case 0: yr = 0.0f; break; case 1: yr = 90.0f * (float)(ri(8) - 4); break; case 2: yr = 180.0f; break; default: yr = (float)(rd() * 720.0 - 360.0); }
    uint32_t yb; memcpy(&yb, &yr, 4);
    printf("C %s", CT[ty]); phex(x); phex(y); phex(z); phex(v[0]); phex(v[1]); phex(v[2]);
    double px = 0, pz = 0; int fuel = 0;
    if (ty == 3 && ri(4)) { fuel = ri(3) ? 1 + ri(40) : 3600; switch (ri(4)) { case 0: px = 1; break; case 1: pz = -1; break; case 2: px = rd() - 0.5; pz = rd() - 0.5; break; default: px = (rd() - 0.5) * 1e-3; } }
    printf(" %08x %d %d %d %d", yb, ri(2), ri(6) == 0, ri(4) != 0, fuel); phex(px); phex(0.0); phex(pz);
    int size = ty == 1 ? 27 : ty == 2 ? 5 : 0;
    if (!size || ri(4) == 0) printf(" -\n");
    else {
      int full = ri(5) == 0; printf(" ");
      for (int j = 0; j < size; j++) {
        if (j) printf(",");
        if (full || ri(2)) { int kd = 1 + ri(NITEMS - 1); int c = full ? ITEMS[kd].maxStack : 1 + ri(ITEMS[kd].maxStack); if (ri(4) == 0) kd = 1; printf("%s*%d", ITEMS[kd].name, c > ITEMS[kd].maxStack ? ITEMS[kd].maxStack : c); }
      }
      printf("\n");
    }
    lx = x; ly = y; lz = z; lt = ty;
  }
  int steps = 1 + ri(5);
  for (int i = 0; i < steps; i++) { if (npp && ri(2) == 0) printf("K\n"); else printf("T %d\n", 1 + ri(12)); }
#undef PUT
}
/* Core_tnt: PrimedTnt scenario (server fake level): floor, random blocks (incl. slime / honey), moving-piston BEs pushing
   into the TNT cells, 1-3 TNT (primed at a block position via TntBlock.prime, or explicit state); total ticks < min fuse */
static void genTnt(void) {
  printf("L\n");
  int used[16][16][16]; memset(used, 0, sizeof used);
  { int fl = ri(4); const char *fk = ri(3) ? "sandstone" : ri(2) ? "slime_block" : "honey_block"; if (fl) for (int x = 0; x < 13; x++) for (int z = 0; z < 13; z++) { printf("B %d 0 %d %s\n", x, z, fk); used[x][0][z] = 1; } }
  int nbk = ri(25);
  for (int i = 0; i < nbk; i++) {
    int x = 2 + ri(8), y = 1 + ri(6), z = 2 + ri(8); if (used[x][y][z]) continue; used[x][y][z] = 1;
    const char *k; do k = ri(3) ? BSH_KEYS[1 + ri(BSH_NKEYS - 1)].k : ri(2) ? "slime_block" : "honey_block"; while (!strcmp(k, "tnt[unstable=true]"));
    printf("B %d %d %d %s\n", x, y, z, k);
  }
  int nt = 1 + ri(3), minFuse = 1000, tp[3][3];
  for (int i = 0; i < nt; i++) {
    int x = 2 + ri(8), y = 1 + ri(6), z = 2 + ri(8); tp[i][0] = x; tp[i][1] = y; tp[i][2] = z;
    if (ri(2)) { printf("Q %d %d %d\n", x, y, z); if (80 < minFuse) minFuse = 80; }
    else { int f = 5 + ri(76); printf("N"); phex(rcoord(2, 10)); phex(rcoord(1, 7)); phex(rcoord(2, 10)); phex(rvel()); phex(rvel()); phex(rvel()); printf(" %d\n", f); if (f < minFuse) minFuse = f; }
  }
  int npp = 0;
  for (int k = 0; k < 2 && ri(2); k++) {   /* a moving block entering a primed TNT's cell */
    int a = ri(nt), d = ri(6), x = tp[a][0] - DSTEP[d][0], y = tp[a][1] - DSTEP[d][1], z = tp[a][2] - DSTEP[d][2];
    if (x < 0 || y < 1 || z < 0 || x > 15 || y > 15 || z > 15 || used[x][y][z]) continue; used[x][y][z] = 1;
    const char *mv[] = {"sandstone", "slime_block", "honey_block", "oak_slab[type=bottom]"};
    printf("P %d %d %d %s %d 1 0 %d\n", x, y, z, mv[ri(4)], d, ri(2)); npp++;
  }
  int left = minFuse - 1, steps = 1 + ri(6);
  for (int i = 0; i < steps && left > 0; i++) {
    if (npp && ri(3) == 0) { printf("K\n"); left--; }
    else { int k = 1 + ri(left < 15 ? left : 15); printf("T %d\n", k); left -= k; }
  }
}
static int TNTP = 0;   /* percentage of PrimedTnt scenarios (env ENT_TNT) */
static void gen(int N, uint64_t seed) {
  RS = seed * 2654435761u + 88172645463325252ull;
  const char *moved[] = {"slime_block", "honey_block", "sandstone", "oak_slab[type=bottom]", "oak_slab[type=top]", "glass", "redstone_block",
                         "cobblestone_wall[east=none,north=none,south=none,up=true,west=none]", "rail[shape=north_south]"};
  for (int sc = 0; sc < N; sc++) {
    printf("S %d\n", sc);
    if (TNTP && ri(100) < TNTP) { genTnt(); continue; }
    if (CARTS && ri(100) < CARTS) { genCart(); continue; }
    if (ri(5) == 0) {   /* honey drag: a falling block resting on a horizontally moving honey block */
      int dir = 2 + ri(4), pr = ri(2); double ox = rd() * 0.6 - 0.3, oz = rd() * 0.6 - 0.3;
      printf("P 5 3 5 honey_block %d %d 0 %d\n", dir, ri(2), pr);
      if (ri(2)) printf("B 5 2 5 sandstone\n");
      printf("E"); phex(5.5 + ox); phex(4.0 - 0.0625 + 0.04 * ri(2)); phex(5.5 + oz); phex(0.0); phex(0.0); phex(0.0); printf(" sand\n");
      printf("T 1\nK\nK\nT 1\n");
      continue;
    }
    { int fl = ri(4); const char *fk = ri(3) ? "sandstone" : ri(2) ? "slime_block" : "honey_block"; if (fl) for (int x = 0; x < 13; x++) for (int z = 0; z < 13; z++) printf("B %d 0 %d %s\n", x, z, fk); }
    int nbk = ri(30), used[16][16][16]; memset(used, 0, sizeof used);
    for (int i = 0; i < nbk; i++) {
      int x = 2 + ri(8), y = 1 + ri(8), z = 2 + ri(8);
      if (used[x][y][z]) continue; used[x][y][z] = 1;
      const char *k; do k = ri(3) ? BSH_KEYS[1 + ri(BSH_NKEYS - 1)].k : ri(2) ? "slime_block" : "honey_block"; while (!strcmp(k, "tnt[unstable=true]"));   /* Core_tnt: no packed BS for unstable TNT */
      printf("B %d %d %d %s\n", x, y, z, k);
    }
    int np = ri(4), pp[4][3], npp = 0;
    for (int i = 0; i < np; i++) {
      int x = 2 + ri(8), y = 1 + ri(8), z = 2 + ri(8);
      if (used[x][y][z]) continue; used[x][y][z] = 1;
      pp[npp][0] = x; pp[npp][1] = y; pp[npp][2] = z; npp++;
      int dir = ri(6), ext = ri(2), src = ri(3) == 0, pr = ri(2);
      static const char *DN[6] = {"down", "up", "north", "south", "west", "east"};
      char mk[160];
      if (src && ext) sprintf(mk, "piston_head[facing=%s,short=false,type=%s]", DN[dir], ri(2) ? "sticky" : "normal");
      else if (src) sprintf(mk, "%s[extended=false,facing=%s]", ri(2) ? "sticky_piston" : "piston", DN[dir]);
      else strcpy(mk, moved[ri(3) ? ri(2) : ri(9)]);
      printf("P %d %d %d %s %d %d %d %d\n", x, y, z, mk, dir, ext, src, pr);
    }
    int ne = 1 + ri(3);
    for (int i = 0; i < ne; i++) {
      printf("E");
      if (npp && ri(3)) { int a = ri(3); for (int k = 0; k < 3; k++) phex(pp[a % npp][k] + (k == 1 ? -0.5 : 0.0) + (rd() * 3.0 - 1.5) * (ri(3) ? 1.0 : 0.0) + 0.5 * (k != 1)); }
      else { phex(rcoord(2, 10)); phex(rcoord(1, 9)); phex(rcoord(2, 10)); }
      phex(rvel()); phex(rvel()); phex(rvel()); printf(" sand\n");
    }
    int steps = 1 + ri(6);
    for (int i = 0; i < steps; i++) { if (npp && ri(3)) printf("K\n"); else printf("T %d\n", 1 + ri(npp ? 3 : 8)); }
  }
}
/* ------------------------------------------------------------------ pure table checks */
static void pure(void) {
  if (!VSH_INIT) vsh_init();
  for (int i = 0; i < BSH_NKEYS; i++) {
    BS b = 0; int f = 0;
    for (int h = 0; h < VSH_CAP; h++) if (VSH[h].id == i) { b = VSH[h].k; f = 1; break; }
    int lg = 0; for (int a = 0; a < 3; a++) { const VS *v = &BSH_SHAPES[BSH_KEYS[i].col]; if (vs_min(v, 0, a) < 0.0 || vs_max(v, 0, a) > 1.0) lg = 1; }   /* states without a packed BS (tnt[unstable=true]): Java's formula on the table shape */
    printf("%s %d", BSH_KEYS[i].k, f ? largeShape(S, b) : lg);
    AABB bx[64]; int n = vs_toAabbs(&BSH_SHAPES[BSH_KEYS[i].col], bx, 64);
    for (int k = 0; k < n; k++) printf(" %016llx,%016llx,%016llx,%016llx,%016llx,%016llx", (unsigned long long)bitsOf(bx[k].lo[0]), (unsigned long long)bitsOf(bx[k].lo[1]),
                                       (unsigned long long)bitsOf(bx[k].lo[2]), (unsigned long long)bitsOf(bx[k].hi[0]), (unsigned long long)bitsOf(bx[k].hi[1]), (unsigned long long)bitsOf(bx[k].hi[2]));
    printf("\n");
  }
  for (int j = 1; j < NITEMS; j++) printf("item %s %d\n", ITEMS[j].name, ITEMS[j].maxStack);
}
int main(int argc, char **argv) {
  S = calloc(1, sizeof(St));
  for (long i = 0; i < NCELL; i++) S->cell[i] = AIRCELL;
  if (getenv("ENT_CARTS")) CARTS = atoi(getenv("ENT_CARTS"));
  if (getenv("ENT_TNT")) TNTP = atoi(getenv("ENT_TNT"));
  if (argc == 4 && !strcmp(argv[1], "gen")) { gen(atoi(argv[2]), strtoull(argv[3], 0, 10)); return 0; }
  if (argc == 3 && !strcmp(argv[1], "run")) { int r = run(argv[2]);
    fprintf(stderr, "coverage: pistonMove %ld bounce %ld honeyStuck %ld fixBase %ld honeySlide %ld slimeStep %ld restitution %ld pistonLimit %ld supportRetry %ld insideIter>0 %ld travelWalk %ld\n",
            ECOV[0], ECOV[1], ECOV[2], ECOV[3], ECOV[4], ECOV[5], ECOV[6], ECOV[7], ECOV[8], ECOV[9], ECOV[10]);
    fprintf(stderr, "minecarts: slope %ld halt %ld boost %ld kick %ld exitY %ld offRail %ld hopperToggle %ld pushNoDot %ld pushFurnOther %ld pushFurnSelf %ld pushAvg %ld hopperPull %ld furnProject %ld furnPush %ld flip %ld cartCollider %ld detectorPress %ld\n",
            ECOV[12], ECOV[13], ECOV[14], ECOV[15], ECOV[16], ECOV[17], ECOV[18], ECOV[19], ECOV[20], ECOV[21], ECOV[22], ECOV[23], ECOV[24], ECOV[25], ECOV[26], ECOV[27], ECOV[28]);
    return r; }
  if (argc == 2 && !strcmp(argv[1], "pure")) { pure(); return 0; }
  fprintf(stderr, "usage: ent_test gen N SEED | run FILE | pure\n"); return 2;
}
