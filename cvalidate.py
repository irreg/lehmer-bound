# validation of the C search ./lsearch on the generalized equation n - 2 phi(n) = e.
# Part A: brute force (bvalidate.brute) vs C for many e.  Part B: planted large instances (random descent).
import sys, random, subprocess, time
from math import gcd
import bvalidate as V
import bsearch as B

import os
LS = os.environ.get('LSBIN', './lsearch4')

def run_c(Nexp, e, wmin, J, G=0, split=3, th=6, mant=1):
    out = subprocess.run([LS, str(Nexp), str(e), str(wmin), str(J), str(G), str(split), str(th), str(mant)],
                         capture_output=True, text=True, check=True).stdout
    sols = set(); fin = None
    for line in out.split('\n'):
        w = line.split()
        if not w: continue
        if w[0] == 'SURV':
            m, phi, R, W = map(int, w[1:5])
            n = V.resolve(m, phi, R, W, e)
            if n is not None: sols.add(n)
        elif w[0] == 'ONE':
            m, p = int(w[1]), int(w[2])
            if B.is_prime(p): sols.add(m * p)
        elif w[0] == 'FINAL':
            fin = line
    return sols, fin

def bound(n):
    """N = mant * 10^ex >= n with mant < 10^18"""
    s = str(n); L = len(s)
    if L <= 18: return 0, n
    ex = L - 18
    mant = -(-n // 10 ** ex)
    return ex, mant

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == 'A':
        Nexp = int(sys.argv[2]); J = int(sys.argv[3]); K = int(sys.argv[4]); seed = int(sys.argv[5])
        N0 = 10 ** Nexp
        t0 = time.time()
        res, cnt = V.brute(N0, 5 * 10**7)
        B.init_sieve(10**6)
        random.seed(seed)
        es = sorted(res)
        pick = es[:40] + random.sample(es[40:], max(0, min(K - 40, len(es) - 40))) + [1, 3, 5]
        bad = 0; tested = 0; nsol = 0
        for e in pick:
            for wmin in (2, 3):
                want = set(n for (n, w) in res.get(e, []) if w >= wmin)
                got, fin = run_c(Nexp, e, wmin, J, float(os.environ.get('CVG', '0')), 2, 2)
                tested += 1; nsol += len(want)
                if got != want:
                    bad += 1; print("MISMATCH e", e, "wmin", wmin, "want", sorted(want), "got", sorted(got), fin)
        print("C PART A N0=1e%d J=%d: %d cases, %d brute solutions, mismatches %d, time %.0f" % (Nexp, J, tested, nsol, bad, time.time() - t0))
    else:
        Nexp = int(sys.argv[2]); cnt = int(sys.argv[3]); wmin = int(sys.argv[4]); J = int(sys.argv[5]); seed = int(sys.argv[6])
        random.seed(seed)
        N = 10 ** Nexp
        B.setup(N, 1, wmin, J, 10**7)
        made = ok = tries = 0; t0 = time.time()
        while made < cnt and tries < 10**6:
            tries += 1
            P, m, phi, d = 4, 1, 1, 0
            n = None
            while True:
                A = 2 * phi - m; r = max(1, wmin - d)
                if r <= 1 and random.random() < 0.5:
                    p = (m - 1) // A + 1
                    if p % 2 == 0: p -= 1
                    while p > P and not (B.is_prime(p) and gcd(m, p - 1) == 1): p -= 2
                    if p > P and m * p <= N:
                        n = m * p; e = n - 2 * phi * (p - 1)
                    break
                t = m // A; p = max(P, t + 1); kmin = max(r, 2); ch = []
                while len(ch) < 60:
                    p = B.nextprime(p); k = kmin; pk = p ** k; qk = (p - 1) ** k
                    while m * pk <= 2 * phi * qk: k += 1; pk *= p; qk *= p - 1
                    kmin = k
                    if m * pk >= N: break
                    if gcd(m, p - 1) == 1: ch.append(p)
                if not ch: break
                p = ch[min(len(ch) - 1, int(random.expovariate(0.4)))]
                P, m, phi, d = p, m * p, phi * (p - 1), d + 1
            if n is None or e >= 2 ** 100: continue
            made += 1
            ex, mant = bound(n + random.randrange(0, n))
            got, fin = run_c(ex, e, wmin, J, float(os.environ.get('CVG', '0')), 6, 6, mant)
            if n in got: ok += 1
            else: print("MISSED planted n", n, "e", e, "omega", d + 1, fin, flush=True)
            if made % 10 == 0:
                print("planted", made, "ok", ok, "last n %.3e omega %d" % (n, d + 1), fin, "time %.0f" % (time.time() - t0), flush=True)
        print("C PART B 1e%d: planted %d found %d (tries %d) time %.0f" % (Nexp, made, ok, tries, time.time() - t0))
