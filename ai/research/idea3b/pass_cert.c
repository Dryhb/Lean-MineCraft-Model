// Exhaustive check of the PASS LEMMA (power off-source re-use) in a comoving window, tick level.
// One x-line of blocks next to a moving power block X (all moves +x).  Cells c = -A..B relative to X's x.
// Cell state: 0 empty, 1+tm (block, tm = remaining busy ticks 0..2).  X has its own timer.
// Per tick: X (if free) may move; each free block may stay / move(+1) / fire (stationary, busy 3).
// Move legal iff target empty or its block also moves (line push); at the front edge B always allowed.
// Fire "nonempty" iff the block in front moves this tick (or c==B).  New blocks may enter at cell -A from behind
// (busy 2 after the move) and, when X moves, an arbitrary cell appears at B (frame shift).
// Boundaries D (offsets d): pass_d = X moves & block at d stays;  cross_d = X stays & block moves d-1 -> d.
// attribution at d = X moves & block at d FIRES (nonempty if NE=1); A counted once per tick if LINE=1 (max 1).
// Reward per tick = A - lam*[X free and stays] - kap*sum_d(pass_d - cross_d).  Max mean cycle by value iteration.
// Claim: with kap=1 the max mean is <= 0 for lam = LAMBDA*  (per boundary 1, per line ?).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int B_, NC, NE, LINE; double lam, kap, KP[8];
long NS;
static inline int cell(long s, int i) { return (s >> (3 * i)) & 7; }
int BETA; int ND, D[8]; int A_;
static int ATT_HERE(int i){ for(int k=0;k<ND;k++) if (D[k]+A_==i) return 1; return 0; }
// state = cells (2 bits each) + X timer (2 bits) at top
typedef struct { int to; signed char a, sl; float dr; } Edge;
Edge *E; long *off; long NEd;
void gen(long s, void (*emit)(long, long, int, int, double), long src) {
  int xt = (s >> (3 * NC)) & 3; int c[16];
  for (int i = 0; i < NC; i++) c[i] = cell(s, i);
  int fr[16], nf = 0, ex[16], nx = 0; for (int i = 0; i < NC; i++) { if (c[i] == 1) fr[nf++] = i; if (c[i] == 4 || c[i] == 5) ex[nx++] = i; }
  int NA = BETA ? 4 : 3;
  long ncomb = 1; for (int k = 0; k < nf; k++) ncomb *= NA; for (int k = 0; k < nx; k++) ncomb *= 2;
  for (int xm = 0; xm < (xt == 0 ? 2 : 1); xm++)
    for (long cb = 0; cb < ncomb; cb++) {
      int act[16] = {0}; long t = cb;
      for (int k = 0; k < nf; k++) { act[fr[k]] = t % NA; t /= NA; } // 0 stay 1 move 2 fire(beta0) 3 fire-and-stay-extended
      for (int k = 0; k < nx; k++) { act[ex[k]] = (t % 2) ? 4 : 5; t /= 2; } // 4 retract now, 5 stay extended
      int ok = 1;
      for (int i = 0; i < NC && ok; i++) {
        if (act[i] == 1 && i < NC - 1) { if (!(c[i + 1] == 0 || act[i + 1] == 1)) ok = 0; }
        if ((act[i] == 2 || act[i] == 3) && NE && i < NC - 1) { if (!(c[i + 1] && act[i + 1] == 1)) ok = 0; }
      }
      if (!ok) continue;
      for (int ent = 0; ent < 2; ent++) {
        // entering block at cell 0 from behind: cell 0 must be empty or moving
        if (ent && !(c[0] == 0 || act[0] == 1)) continue;
        int nc[17]; for (int i = 0; i <= NC; i++) nc[i] = 0;
        for (int i = 0; i < NC; i++) if (c[i]) {
          int tm = c[i] - 1, ntm; int nv;
          if (c[i] == 4 || c[i] == 5) nv = (act[i] == 4) ? 3 : ((xm && c[i] == 4 && ATT_HERE(i)) ? 5 : c[i]); else if (act[i] == 3) nv = (xm && ATT_HERE(i)) ? 5 : 4; else { ntm = ((act[i]==1||act[i]==2) ? 2 : (tm > 0 ? tm - 1 : 0)); nv = 1 + ntm; }
          int p = i + (act[i] == 1);
          if (p < NC) nc[p] = nv; // leaves at front edge if p==NC
        }
        if (ent) nc[0] = 3;
        int a = 0; double dr = 0;
        for (int k = 0; k < ND; k++) {
          int d = D[k] + A_; // cell index of boundary
          if (xm) { if (c[d] && act[d] != 1) dr += KP[k]; if (c[d] && (act[d] == 2 || act[d] == 3 || c[d] == 4)) a++; }
          else { if (d - 1 >= 0 && c[d - 1] && act[d - 1] == 1) dr -= KP[k]; if (d == 0 && ent) dr -= KP[k]; }
        }
        if (LINE && a > 1) a = 1;
        int sl = (xt == 0 && !xm);
        int nxt = xm ? 2 : (xt > 0 ? xt - 1 : 0);
        if (!xm) {
          long ns = 0; for (int i = 0; i < NC; i++) ns |= (long)nc[i] << (3 * i);
          ns |= (long)nxt << (3 * NC); emit(src, ns, a, sl, dr);
        } else { // frame shift: cell i -> i-1, new cell at NC-1 arbitrary
          for (int nw = 0; nw < 6; nw++) {
            long ns = 0; for (int i = 1; i < NC; i++) ns |= (long)nc[i] << (3 * (i - 1));
            ns |= (long)nw << (3 * (NC - 1)); ns |= (long)nxt << (3 * NC); emit(src, ns, a, sl, dr);
          }
        }
      }
    }
}
long cnt; int pass2;
void emit(long src, long ns, int a, int sl, double dr) {
  if (pass2) { E[cnt].to = ns; E[cnt].a = a; E[cnt].sl = sl; E[cnt].dr = dr; }
  cnt++;
}
int main(int argc, char **argv) {
  BETA = getenv("BETA") ? 1 : 0; A_ = atoi(argv[1]); B_ = atoi(argv[2]); NE = atoi(argv[3]); LINE = atoi(argv[4]); kap = atof(argv[5]);
  ND = argc - 7; double lams = atof(argv[6]);
  for (int k = 0; k < ND; k++) { char *p; D[k] = strtol(argv[7 + k], &p, 10); KP[k] = (*p == ':') ? atof(p + 1) : 1.0; }
  NC = A_ + B_ + 1; NS = 1L << (3 * NC + 2);
  off = malloc(sizeof(long) * (NS + 1));
  cnt = 0; pass2 = 0;
  for (long s = 0; s < NS; s++) { off[s] = cnt; if (((s >> (3 * NC)) & 3) == 3) continue; { int bad = 0; for (int i = 0; i < NC; i++) if (cell(s, i) > 5) bad = 1; if (bad) continue; } gen(s, emit, s); }
  off[NS] = cnt; NEd = cnt; E = malloc(sizeof(Edge) * NEd); cnt = 0; pass2 = 1;
  for (long s = 0; s < NS; s++) { if (((s >> (3 * NC)) & 3) == 3) continue; { int bad = 0; for (int i = 0; i < NC; i++) if (cell(s, i) > 5) bad = 1; if (bad) continue; } gen(s, emit, s); }
  fprintf(stderr, "states %ld edges %ld\n", NS, NEd);

  // EXACT certificate: integer rewards w = LS*a - LN*sl - LK*dr  (lam = LN/LS, kap = LK/LS); find integer potential
  // V >= 0 with w_e + V(to) <= V(from) for every edge (Bellman-Ford longest path; exists iff no positive cycle).
  int LS = atoi(getenv("LS")), LN = atoi(getenv("LN")), LK = atoi(getenv("LK"));
  long *P = calloc(NS, sizeof(long)); int changed = 1, it = 0;
  while (changed && it < 100000) { changed = 0; it++;
    for (long s = 0; s < NS; s++) for (long e = off[s]; e < off[s + 1]; e++) {
      long w = LS * E[e].a - LN * E[e].sl - (long)(LK * E[e].dr + (E[e].dr >= 0 ? 0.5 : -0.5)) + P[E[e].to];
      if (w > P[s]) { P[s] = w; changed = 1; } } }
  long viol = 0, maxP = 0;
  for (long s = 0; s < NS; s++) { if (P[s] > maxP) maxP = P[s]; for (long e = off[s]; e < off[s + 1]; e++) {
      long w = LS * E[e].a - LN * E[e].sl - (long)(LK * E[e].dr + (E[e].dr >= 0 ? 0.5 : -0.5)) + P[E[e].to];
      if (w > P[s]) viol++; } }
  printf("certificate lam=%d/%d kap=%d/%d: iterations %d, violations %ld, max potential %ld -> %s\n", LN, LS, LK, LS, it, viol, maxP,
         (viol == 0 && it < 100000) ? "VALID (A <= lam*slack + kap*dR + const)" : "FAILED (positive cycle)");
  if (getenv("DUMP")) { FILE *f = fopen(getenv("DUMP"), "w"); for (long s = 0; s < NS; s++) if (off[s] < off[s + 1]) fprintf(f, "%ld %ld\n", s, P[s]); fclose(f); }
  return 0;
  double *V = calloc(NS, sizeof(double)), *W = calloc(NS, sizeof(double));
  for (double lm = lams; lm < lams + 0.051; lm += 0.05) {
    lam = lm; memset(V, 0, sizeof(double) * NS);
    double hi = 0, lo = 0;
    for (int it = 0; it < 3000; it++) {
      hi = -1e18; lo = 1e18;
      for (long s = 0; s < NS; s++) {
        if (off[s] == off[s + 1]) { W[s] = V[s]; continue; }
        double best = -1e18;
        for (long e = off[s]; e < off[s + 1]; e++) {
          double r = E[e].a - lam * E[e].sl - kap * E[e].dr + V[E[e].to];
          if (r > best) best = r;
        }
        W[s] = 0.5 * V[s] + 0.5 * best;
        double df = 2 * (W[s] - V[s]); if (df > hi) hi = df; if (df < lo) lo = df;
      }
      double *tmp = V; V = W; W = tmp;
    }
    printf("lam %.2f kap %.2f  max-mean in [%.6f, %.6f]\n", lam, kap, lo, hi); fflush(stdout);
    if (getenv("CYCLE")) { // follow greedy policy, print last 24 steps
      long s = 0; for (long q = 0; q < NS; q++) if (off[q] < off[q + 1]) { s = q; break; }
      for (int st = 0; st < 400; st++) {
        double best = -1e18; long be = -1;
        for (long e = off[s]; e < off[s + 1]; e++) {
          double r = E[e].a - lam * E[e].sl - kap * E[e].dr + V[E[e].to];
          if (r > best + 1e-9) { best = r; be = e; }
        }
        if (st >= 376) {
          printf("X%ld |", (s >> (3 * NC)) & 3);
          for (int i = 0; i < NC; i++) { int v = cell(s, i); printf("%c", v == 5 ? 'e' : v == 4 ? 'E' : v ? '0' + v - 1 : '.'); if (i == A_ - 1) printf("|"); }
          printf("  a=%d sl=%d dr=%.2f\n", E[be].a, E[be].sl, E[be].dr);
        }
        s = E[be].to;
      }
    }
  }
}
