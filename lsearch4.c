/* C port of bsearch.py: size-bounded exhaustive search for n <= N with n - 2 phi(n) = E,
   n odd squarefree, primes >= 5, C-sequence, >= WMIN primes, proper prefixes D(m) = 2phi(m)-m > 0.
   Pinned leaf: R = E m^{-1} (mod 2phi(m)), W = (mR-E)/(2phi(m)) = phi(R); test 2^W = 1 (mod R).
   Exact integer arithmetic: u128 for m, phi, R, W; u256 for products compared with N.
   usage: lsearch N_exp10 E WMIN J G SPLIT THREADS [Nmant]   (N = Nmant * 10^N_exp10, Nmant default 1)
   Prints survivors ("SURV m phi R W"), one-prime candidates ("ONE m p"), stats. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

typedef unsigned __int128 u128;
typedef __int128 i128;
typedef uint64_t u64;
typedef struct { u128 lo, hi; } u256;

static const u128 U128MAX = ~(u128)0;

static inline u256 mk256(u128 x) { u256 r = {x, 0}; return r; }
static inline int cmp256(u256 a, u256 b) {
  if (a.hi != b.hi) return a.hi < b.hi ? -1 : 1;
  if (a.lo != b.lo) return a.lo < b.lo ? -1 : 1;
  return 0;
}
static inline u256 mul128(u128 a, u128 b) {
  u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
  u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
  u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
  u256 r;
  r.lo = (mid << 64) | (u64)p00;
  r.hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
  return r;
}
static const u256 SAT = { ~(u128)0, ((u128)1 << 126) };   /* saturation value, > any N used */
/* x * s with saturation at SAT */
static inline u256 mul256_64(u256 x, u64 s) {
  if (x.hi >= ((u128)1 << 120)) return SAT;
  u256 a = mul128(x.lo, s);
  u256 b = mul128(x.hi, s);
  if (b.hi) return SAT;
  u256 r; r.lo = a.lo; r.hi = a.hi + b.lo;
  if (r.hi < a.hi || cmp256(r, SAT) > 0) return SAT;
  return r;
}
static inline u256 mul256_128(u256 x, u128 s) {   /* saturating */
  if (s == 0) return mk256(0);
  if ((s >> 64) == 0) return mul256_64(x, (u64)s);
  if (x.hi) return SAT;
  u256 r = mul128(x.lo, s);
  if (cmp256(r, SAT) > 0) return SAT;
  return r;
}
static inline u256 sub256(u256 a, u256 b) {
  u256 r; r.lo = a.lo - b.lo; r.hi = a.hi - b.hi - (a.lo < b.lo); return r;
}
static inline u256 shl1_256(u256 a) { u256 r; r.hi = (a.hi << 1) | (a.lo >> 127); r.lo = a.lo << 1; return r; }
/* floor(n / d) assuming result < 2^128 (checked by caller via n.hi < d); bitwise long division */
static u128 div256_128(u256 n, u128 d, u128 *rem) {
  if (n.hi == 0) { if (rem) *rem = n.lo % d; return n.lo / d; }
  /* remainder r < d, process 128 bits of n.lo after initial r = n.hi (n.hi < d) */
  u128 r = n.hi, q = 0;
  for (int i = 127; i >= 0; i--) {
    int top = (int)(r >> 127);
    r = (r << 1) | ((n.lo >> i) & 1);
    q <<= 1;
    if (top || r >= d) { r -= d; q |= 1; }
  }
  if (rem) *rem = r;
  return q;
}
static inline long double ld256(u256 x) { return (long double)x.hi * 3.4028236692093846346e38L + (long double)x.lo; }
static inline u256 add256(u256 a, u256 b) { u256 r; r.lo = a.lo + b.lo; r.hi = a.hi + b.hi + (r.lo < a.lo); return r; }
/* exact floor(n / d), d >= 1, quotient < 2^126 assumed (caller checks n.hi < d / 4) */
static u128 xdiv256(u256 n, u128 d) {
  if (n.hi == 0) return n.lo / d;
  long double ld = ld256(n) / (long double)d;
  u128 q = (u128)ld;
  for (int it = 0; it < 8; it++) {
    u256 P = mul128(q, d);
    if (cmp256(P, n) > 0) {
      u256 D = sub256(P, n);
      u128 a = (u128)(ld256(D) / (long double)d) + 1;
      q -= a;
    } else {
      u256 R = sub256(n, P);
      if (R.hi == 0 && R.lo < d) return q;
      u128 a = (u128)(ld256(R) / (long double)d);
      if (a == 0) a = 1;
      q += a;
    }
  }
  return div256_128(n, d, NULL);   /* fallback (should not happen) */
}
/* floor(n / d) for u256 n, u128 d, saturating to U128MAX if quotient >= 2^128 */
static u128 div256_128_sat(u256 n, u128 d) {
  if (n.hi >= (d >> 2)) return (n.hi >= d) ? U128MAX : div256_128(n, d, NULL);
  return xdiv256(n, d);
}
static u128 gcd128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }

/* inverse of a mod M (gcd 1 assumed, M >= 2), via extended Euclid on signed 128-bit */
static u64 inv64(u64 a, u64 M) {
  int64_t r0 = (int64_t)M, r1 = (int64_t)(a % M); i128 s0 = 0, s1 = 1;
  while (r1 != 0) { int64_t q = r0 / r1, t = r0 - q * r1; r0 = r1; r1 = t; i128 u = s0 - (i128)q * s1; s0 = s1; s1 = u; }
  if (r0 != 1) { fprintf(stderr, "inv64: not invertible\n"); exit(3); }
  s0 %= (i128)M; if (s0 < 0) s0 += (i128)M;
  return (u64)s0;
}
static u128 inv128(u128 a, u128 M) {
  if ((M >> 62) == 0) return inv64((u64)(a % M), (u64)M);
  i128 r0 = (i128)M, r1 = (i128)(a % M), s0 = 0, s1 = 1;
  while (r1 != 0) {
    i128 q = r0 / r1, t;
    t = r0 - q * r1; r0 = r1; r1 = t;
    t = s0 - q * s1; s0 = s1; s1 = t;
  }
  if (r0 != 1) { fprintf(stderr, "inv128: not invertible\n"); exit(3); }
  s0 %= (i128)M; if (s0 < 0) s0 += (i128)M;
  return (u128)s0;
}

/* ---------- Montgomery arithmetic modulo odd R < 2^126 ---------- */
typedef struct { u128 n, ninv, one; } mont_t;   /* ninv = -n^{-1} mod 2^128, one = 2^128 mod n */
static inline void mont_init(mont_t *M, u128 n) {
  u128 x = n;                       /* n*x = 1 mod 8 */
  for (int i = 0; i < 7; i++) x *= 2 - n * x;
  M->n = n; M->ninv = (u128)0 - x;
  M->one = ((u128)0 - n) % n;
}
static inline u128 mont_mul(const mont_t *M, u128 a, u128 b) {
  u256 T = mul128(a, b);
  u128 mq = T.lo * M->ninv;
  u256 mn = mul128(mq, M->n);
  /* (T + mn) / 2^128 ; low parts sum to 0 mod 2^128 */
  u128 carry = (T.lo + mn.lo < T.lo) ? 1 : 0;
  if (T.lo == 0 && mn.lo == 0) carry = 0;
  u128 t = T.hi + mn.hi + carry;
  if (t >= M->n) t -= M->n;
  return t;
}
/* 2^e mod n == 1 ? */
static int pow2_is_one(u128 e, u128 n) {
  if (n == 1) return 0;
  mont_t M; mont_init(&M, n);
  u128 x = M.one;                    /* Montgomery form of 1 */
  int top = 127; while (top >= 0 && !((e >> top) & 1)) top--;
  for (int i = top; i >= 0; i--) {
    x = mont_mul(&M, x, x);
    if ((e >> i) & 1) { x <<= 1; if (x >= n) x -= n; }
  }
  return x == M.one;
}
/* b^e mod n for 64-bit */
static u64 powmod64(u64 b, u64 e, u64 n) {
  u128 r = 1, x = b % n;
  while (e) { if (e & 1) r = r * x % n; x = x * x % n; e >>= 1; }
  return (u64)r;
}
static int is_prime64(u64 n) {
  if (n < 2) return 0;
  static const u64 sp[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  for (int i = 0; i < 12; i++) { if (n % sp[i] == 0) return n == sp[i]; }
  u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
  for (int i = 0; i < 12; i++) {
    u64 x = powmod64(sp[i], d, n);
    if (x == 1 || x == n - 1) continue;
    int ok = 0;
    for (int j = 1; j < s; j++) { x = (u128)x * x % n; if (x == n - 1) { ok = 1; break; } }
    if (!ok) return 0;
  }
  return 1;
}

/* ---------- sieve (odd-only bitset) ---------- */
static u64 SLIM;
static uint8_t *SB;   /* bit i set => 2i+1 composite */
static void sieve_init(u64 lim) {
  SLIM = lim;
  u64 nb = lim / 2 + 1;
  SB = calloc(nb / 8 + 1, 1);
  SB[0] |= 1;   /* 1 is not prime */
  for (u64 i = 3; i * i <= lim; i += 2) if (!(SB[i / 2 / 8] >> ((i / 2) % 8) & 1))
    for (u64 j = i * i; j <= lim; j += 2 * i) SB[j / 2 / 8] |= (uint8_t)(1 << ((j / 2) % 8));
}
static inline int sv_isprime(u64 x) { return (x & 1) && !(SB[x / 2 / 8] >> ((x / 2) % 8) & 1); }
/* per-thread segmented sieve beyond SLIM: window of SEGW odd numbers starting at seg_lo (odd) */
#define SEGW (1u << 22)
static __thread u64 seg_lo = 0; static __thread uint8_t *seg = NULL;   /* seg[i]=1: seg_lo+2i composite */
static void seg_fill(u64 lo) {
  if (!seg) seg = malloc(SEGW);
  if (!(lo & 1)) lo--;
  seg_lo = lo; memset(seg, 0, SEGW);
  u64 hi = lo + 2 * (u64)SEGW;
  for (u64 q = 3; q * q < hi; q += 2) {
    if (q <= SLIM && !sv_isprime(q)) continue;
    u64 st = (lo + q - 1) / q * q; if (!(st & 1)) st += q; if (st < q * q) st = q * q;
    for (u64 x = st; x < hi; x += 2 * q) seg[(x - lo) / 2] = 1;
  }
}
static u64 nextprime(u64 p) {           /* least prime > p, p >= 4 */
  u64 q = p + 1; if (!(q & 1)) q++;
  while (q <= SLIM) { if (sv_isprime(q)) return q; q += 2; }
  if ((u64)SLIM * SLIM < q + 4 * (u64)SEGW) { while (!is_prime64(q)) q += 2; return q; }
  for (;;) {
    if (!seg || q < seg_lo || q >= seg_lo + 2 * (u64)SEGW) seg_fill(q);
    while (q < seg_lo + 2 * (u64)SEGW) { if (!seg[(q - seg_lo) / 2]) return q; q += 2; }
  }
}

/* ---------- search ---------- */
static u256 NB;          /* the bound N */
static double NDBL;
static u128 E;
static int WMIN, JLEAF, SPLIT;
static double GAD;
static u64 P1PRIMES[] = {5,7,11,13,17,19,23,29,31,37,41,43,47};

typedef struct {
  u64 nodes, leaves, cands, mods, loop, one, maxp, surv;
  FILE *out; pthread_mutex_t *mu;
} st_t;

typedef struct { u64 P; u128 m, phi; int d; } task_t;
static task_t *TASKS; static size_t NTASKS, CAPTASKS;
static void push_task(u64 P, u128 m, u128 phi, int d) {
  if (NTASKS == CAPTASKS) { CAPTASKS = CAPTASKS ? 2 * CAPTASKS : 1024; TASKS = realloc(TASKS, CAPTASKS * sizeof(task_t)); }
  TASKS[NTASKS].P = P; TASKS[NTASKS].m = m; TASKS[NTASKS].phi = phi; TASKS[NTASKS].d = d; NTASKS++;
}

static void print_u128(FILE *f, u128 x) {
  char buf[64]; int i = 63; buf[i] = 0;
  if (x == 0) { fputs("0", f); return; }
  while (x) { buf[--i] = '0' + (int)(x % 10); x /= 10; }
  fputs(buf + i, f);
}

static u128 CCAP;
static void dpush(u64 P, u128 m, u128 phi, int d);
static void node(u64 P, u128 m, u128 phi, int d, st_t *st, int collect) {
  st->nodes++;
  u128 M2 = 2 * phi;
  if (M2 <= m) { fprintf(stderr, "A<=0\n"); exit(4); }
  u128 A = M2 - m;
  int r = WMIN - d; if (r < 1) r = 1;
  u128 Rmax = div256_128_sat(NB, m);
  if (Rmax < 2) return;
  u128 R0;
  {   /* R0 = E * m^{-1} mod M2 */
    u128 iv = inv128(m, M2);
    if (E == 1) R0 = iv;
    else { u256 pr = mul128(E % M2, iv); u128 rm; div256_128(pr, M2, &rm); R0 = rm; }
  }
  /* Rlo = max(2, (P+2)^r); only needed if Rlo <= Rmax */
  u128 c = 0, first = 0;
  int rlo_ok;
  u128 rl = 0;
  {
    double lr = r * log((double)(P + 2)), lmx = log((double)Rmax);
    if (lr > lmx + 1e-9) rlo_ok = 0;
    else {
      u256 Rlo = mk256(1);
      for (int i = 0; i < r; i++) Rlo = mul256_64(Rlo, P + 2);
      if (cmp256(Rlo, mk256(2)) < 0) Rlo = mk256(2);
      rlo_ok = cmp256(Rlo, mk256(Rmax)) <= 0;
      rl = Rlo.lo;
    }
  }
  if (rlo_ok) {
    u128 R0;
    {   /* R0 = E * m^{-1} mod M2 */
      u128 iv = inv128(m, M2);
      if (E == 1) R0 = iv;
      else { u256 pr = mul128(E % M2, iv); u128 rm; div256_128(pr, M2, &rm); R0 = rm; }
    }
    first = (R0 >= rl) ? R0 : R0 + ((rl - R0 + M2 - 1) / M2) * M2;
    c = (first <= Rmax) ? (Rmax - first) / M2 + 1 : 0;
  }
  int leaf = (d >= 1) && (c <= (u128)JLEAF);
  if (d >= 1 && !leaf && GAD < 0 && c <= (u128)CCAP) {
    /* accurate loop-length estimate: binary search the break point p_hi of the prime loop */
    u128 t0 = m / A; double L0 = (double)((t0 + 1 > P) ? t0 + 1 : P);
    double lnm = log((double)m), lnN = log(NDBL), g = log1p((double)A / (double)m);
    int k0 = r > 2 ? r : 2;
    double lo = L0, hi = sqrt(NDBL / (double)m) + 2.0;
    if (hi <= lo) leaf = 1;
    else {
      for (int it = 0; it < 60; it++) {
        double mid = 0.5 * (lo + hi);
        double kab = floor(g / (-log1p(-1.0 / mid))) + 1.0;
        double k = kab > k0 ? kab : k0;
        if (lnm + k * log(mid) >= lnN) hi = mid; else lo = mid;
      }
      double est = (hi - L0) / log(hi > 3.0 ? hi : 3.0);
      leaf = (double)c <= (-GAD) * est;
    }
  }
  if (d >= 1 && !leaf && GAD > 0 && c <= (u128)1000000000) {
    u128 t0 = m / A; u64 L = (u64)((t0 + 1 > P) ? t0 + 1 : P);
    int k = r > 2 ? r : 2;
    u256 mp = mk256(m), Mq = mk256(M2);
    for (int i = 0; i < k; i++) { mp = mul256_64(mp, L); Mq = mul256_64(Mq, L - 1); }
    while (cmp256(mp, Mq) <= 0 && cmp256(mp, NB) < 0) { mp = mul256_64(mp, L); Mq = mul256_64(Mq, L - 1); k++; }
    if (cmp256(mp, NB) < 0) {
      double ph = pow(NDBL / (double)m, 1.0 / k);
      double est = (ph - (double)L) / log(ph > 3.0 ? ph : 3.0);
      leaf = (double)c <= GAD * est;
    } else leaf = 1;
  }
  if (leaf) {
    st->leaves++; st->cands += (u64)c;
    if (c == 0) return;
    /* W0 = (m*first - E)/M2 ; W_i = W0 + i*m */
    u256 Eb = mk256(E);
    /* skip candidates with m R < E (then W < 0: never phi(R)) */
    while (c > 0 && cmp256(mul128(m, first), Eb) < 0) { first += M2; c--; }
    if (c == 0) return;
    u256 mf = mul128(m, first);
    u128 W;
    {   /* exact division X / M2 with X = m first - E divisible by M2 */
      u256 X = sub256(mf, Eb);
      int sh = 0; u128 o = M2; while (!(o & 1)) { o >>= 1; sh++; }
      u128 xl = (sh == 0) ? X.lo : ((X.lo >> sh) | (X.hi << (128 - sh)));
      u128 oi = o; for (int it = 0; it < 7; it++) oi *= 2 - o * oi;
      W = xl * oi;
      u256 chk = mul128(W, M2);
      if (cmp256(chk, X) != 0) { fprintf(stderr, "W not integral\n"); exit(6); }
    }
    /* small-prime filter: primes <= min(P, 47) */
    u64 P1 = 1; for (int i = 0; i < 13; i++) if (P1PRIMES[i] <= P) P1 *= P1PRIMES[i];
    u128 tw = ((u128)1 << r) - 1;
    /* only i with W0 + i m = 0 mod 2^r can pass (m odd): start at i0, step 2^r */
    u128 minv = m;                                   /* m^{-1} mod 2^128 (Newton) */
    for (int it = 0; it < 7; it++) minv *= 2 - m * minv;
    u128 i0 = (((u128)0 - W) * minv) & tw;
    u128 step = tw + 1;
    u128 R = first + i0 * M2; W += i0 * m;
    for (u128 i = i0; i < c; i += step, R += step * M2, W += step * m) {
      if (W >= R) continue;
      if (W & tw) { fprintf(stderr, "stepping bug\n"); exit(9); }
      if (R % 3 == 0) continue;
      if (P1 > 1 && gcd64((u64)(R % P1), P1) != 1) continue;
      st->mods++;
      if (pow2_is_one(W, R)) {
        st->surv++;
        pthread_mutex_lock(st->mu);
        fputs("SURV ", st->out); print_u128(st->out, m); fputc(' ', st->out); print_u128(st->out, phi);
        fputc(' ', st->out); print_u128(st->out, R); fputc(' ', st->out); print_u128(st->out, W); fputc('\n', st->out);
        fflush(st->out);
        pthread_mutex_unlock(st->mu);
      }
    }
    return;
  }
  if (collect && d == collect) { dpush(P, m, phi, d); return; }
  /* one-prime completion */
  if (r <= 1 && m > E && (m - E) % A == 0) {
    u128 p = 1 + (m - E) / A;
    u256 mp = mul128(m, p);
    if (p > P && cmp256(mp, NB) <= 0 && gcd128(m, p - 1) == 1 && (p & 1) && pow2_is_one(p - 1, p)) {
      st->one++;
      pthread_mutex_lock(st->mu);
      fputs("ONE ", st->out); print_u128(st->out, m); fputc(' ', st->out); print_u128(st->out, p); fputc('\n', st->out);
      fflush(st->out);
      pthread_mutex_unlock(st->mu);
    }
  }
  /* loop over the smallest prime p of R (R has >= 2 primes) */
  u128 t = m / A;
  u128 st0 = (t + 1 > P) ? t + 1 : P;
  if (st0 >> 62) {
    u256 mp2 = mul256_128(mul128(m, st0), st0);
    if (cmp256(mp2, NB) >= 0) return;
    fprintf(stderr, "loop start too large\n"); exit(7);
  }
  u64 p = (u64)st0;
  int kmin = r > 2 ? r : 2;
  const double lnm = log((double)m), gA = log1p((double)A / (double)m), lnN = log(NDBL);
  for (;;) {
    p = nextprime(p);
    const double lp = log((double)p), dd = -log1p(-1.0 / (double)p);
    int k = kmin;
    /* abundancy: least k >= kmin with m p^k > M2 (p-1)^k  <=>  k*dd > gA */
    {
      double kk = gA / dd;
      int ke = (int)floor(kk) + 1;            /* candidate least k with k*dd > gA */
      if (fabs(kk - floor(kk + 0.5)) < 1e-9 * (kk + 1)) {
        /* near-integer ratio: decide exactly */
        int k0 = (int)floor(kk + 0.5) - 1; if (k0 < 1) k0 = 1;
        ke = -1;
        for (int kt = k0; kt <= k0 + 3; kt++) {
          u256 a1 = mk256(m), b1 = mk256(M2);
          for (int i = 0; i < kt; i++) { a1 = mul256_64(a1, p); b1 = mul256_64(b1, p - 1); }
          if (cmp256(a1, b1) > 0 || cmp256(a1, SAT) >= 0) { ke = kt; break; }
        }
        if (ke < 0) { fprintf(stderr, "abundancy exact failed\n"); exit(10); }
      }
      if (ke > k) k = ke;
    }
    kmin = k;
    /* size: break iff m p^k >= N */
    {
      double L = lnm + k * lp;
      int brk;
      if (L > lnN + 1e-9) brk = 1;
      else if (L < lnN - 1e-9) brk = 0;
      else {
        u256 a1 = mk256(m);
        for (int i = 0; i < k; i++) a1 = mul256_64(a1, p);
        brk = cmp256(a1, NB) >= 0;
      }
      if (brk) break;
    }
    st->loop++;
    if (p > st->maxp) st->maxp = p;
    if (gcd128(m, (u128)(p - 1)) == 1) {
      if (mul128(m, p).hi >> 120 || mul128(m, p).hi) { fprintf(stderr, "m*p overflow\n"); exit(8); }
      node(p, m * p, phi * (p - 1), d + 1, st, collect);
    }
  }
}

static pthread_mutex_t MU = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t QMU = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t QCV = PTHREAD_COND_INITIALIZER;
static int ACTIVE = 0; static u64 DONE_TASKS = 0, PUSHED = 0;
static int DS = 3, DMAX = 18;
static u128 CCAP = 100000000;
static st_t TOT;
static void dpush(u64 P, u128 m, u128 phi, int d) {
  pthread_mutex_lock(&QMU);
  push_task(P, m, phi, d); PUSHED++;
  pthread_cond_signal(&QCV);
  pthread_mutex_unlock(&QMU);
}
static void *worker(void *arg) {
  (void)arg;
  st_t st; memset(&st, 0, sizeof st); st.out = stdout; st.mu = &MU;
  for (;;) {
    pthread_mutex_lock(&QMU);
    while (NTASKS == 0 && ACTIVE > 0) pthread_cond_wait(&QCV, &QMU);
    if (NTASKS == 0 && ACTIVE == 0) { pthread_cond_broadcast(&QCV); pthread_mutex_unlock(&QMU); break; }
    task_t t = TASKS[--NTASKS]; ACTIVE++;
    pthread_mutex_unlock(&QMU);
    int split = (t.d < DMAX) ? t.d + DS : 0;
    node(t.P, t.m, t.phi, t.d, &st, split);
    pthread_mutex_lock(&QMU);
    ACTIVE--; DONE_TASKS++;
    if ((DONE_TASKS & 0x3FFF) == 0) {
      pthread_mutex_lock(&MU); fprintf(stderr, "tasks done %llu pushed %llu queue %zu\n", (unsigned long long)DONE_TASKS, (unsigned long long)PUSHED, NTASKS); pthread_mutex_unlock(&MU);
    }
    if (NTASKS == 0 && ACTIVE == 0) pthread_cond_broadcast(&QCV);
    pthread_mutex_unlock(&QMU);
  }
  pthread_mutex_lock(&MU);
  TOT.nodes += st.nodes; TOT.leaves += st.leaves; TOT.cands += st.cands; TOT.mods += st.mods;
  TOT.loop += st.loop; TOT.one += st.one; TOT.surv += st.surv; if (st.maxp > TOT.maxp) TOT.maxp = st.maxp;
  pthread_mutex_unlock(&MU);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage: lsearch Nexp E WMIN J G SPLIT THREADS [Nmant] [sieve]\n"); return 1; }
  int nexp = atoi(argv[1]);
  E = (u128)strtoull(argv[2], NULL, 10);
  WMIN = atoi(argv[3]); JLEAF = atoi(argv[4]); GAD = atof(argv[5]); SPLIT = atoi(argv[6]);
  int TH = atoi(argv[7]);
  u64 mant = argc > 8 ? strtoull(argv[8], NULL, 10) : 1;
  u64 slim = argc > 9 ? strtoull(argv[9], NULL, 10) : 100000000ULL;
  const char *progname = argc > 10 ? argv[10] : NULL;
  /* E may exceed 2^64 for planted tests: allow decimal string */
  { u128 e = 0; for (const char *s = argv[2]; *s; s++) e = e * 10 + (u128)(*s - '0'); E = e; }
  u256 n = mk256(mant);
  for (int i = 0; i < nexp; i++) n = mul256_64(n, 10);
  if (cmp256(n, SAT) >= 0) { fprintf(stderr, "N too large\n"); return 1; }
  NB = n; NDBL = (double)mant * pow(10.0, nexp);
  sieve_init(slim);
  DS = SPLIT > 0 ? SPLIT : 3;
  if (argc > 14) {
    u64 rP = strtoull(argv[11], NULL, 10); u128 rm = 0, rphi = 0;
    for (const char *q = argv[12]; *q; q++) rm = rm * 10 + (u128)(*q - '0');
    for (const char *q = argv[13]; *q; q++) rphi = rphi * 10 + (u128)(*q - '0');
    push_task(rP, rm, rphi, atoi(argv[14]));
  } else push_task(4, 1, 1, 0);
  pthread_t th[64];
  for (int i = 0; i < TH; i++) pthread_create(&th[i], NULL, worker, NULL);
  for (int i = 0; i < TH; i++) pthread_join(th[i], NULL);
  fprintf(stderr, "tasks done %llu\n", (unsigned long long)DONE_TASKS);
  printf("FINAL N=%llue%d E=%s WMIN=%d J=%d G=%g nodes %llu leaves %llu cands %llu mods %llu loop %llu one %llu surv %llu maxp %llu\n",
         (unsigned long long)mant, nexp, argv[2], WMIN, JLEAF, GAD,
         (unsigned long long)TOT.nodes, (unsigned long long)TOT.leaves, (unsigned long long)TOT.cands,
         (unsigned long long)TOT.mods, (unsigned long long)TOT.loop, (unsigned long long)TOT.one,
         (unsigned long long)TOT.surv, (unsigned long long)TOT.maxp);
  return 0;
}
