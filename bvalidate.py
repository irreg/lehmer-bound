# validation of bsearch.py on the generalized equation n - 2 phi(n) = e (e > 0).
# Part A: brute force over all admissible n <= N0 (primes >= 5, C-sequence, proper prefixes D > 0, D(n) < 0),
#         compare, for many e, with the solution sets returned by bsearch (one-prime completions + resolved leaf survivors).
# Part B: planted large instances built by a random descent of the search tree, with e := n - 2 phi(n).
import sys, random, time
from math import gcd, isqrt
import bsearch as B

def rho(n):
    if n % 2 == 0: return 2
    for c in range(1, 200):
        x = y = 2; d = 1
        f = lambda v: (v * v + c) % n
        while d == 1:
            x = f(x); y = f(f(y)); d = gcd(abs(x - y), n)
        if d != n: return d
    raise RuntimeError("rho failed")

def factor(n, out):
    if n == 1: return
    if B.is_prime(n): out.append(n); return
    for q in range(2, 10000):
        if n % q == 0:
            out.append(q); factor(n // q, out); return
    d = rho(n); factor(d, out); factor(n // d, out)

def resolve(m, phi, R, W, E):
    """is n = m R a solution? (R squarefree, primes > max prime of m, phi(R) = W, C-sequence, D > 0 on prefixes)"""
    fs = []; factor(R, fs); fs.sort()
    if len(set(fs)) != len(fs): return None
    pm = []; factor(m, pm); P = max(pm)
    if fs[0] <= P: return None
    ph = 1
    for q in fs: ph *= q - 1
    if ph != W: return None
    n = m * R; phn = phi * W
    if n - 2 * phn != E: return None
    if gcd(n, phn) != 1: return None
    # prefix condition
    allp = sorted(pm + fs); mm = 1; pp = 1
    for q in allp[:-1]:
        mm *= q; pp *= q - 1
        if 2 * pp - mm <= 0: return None
    return n

def solutions(tot, E):
    found = set(s[0] for s in tot.sols)
    for (m, phi, R, W) in tot.surv:
        n = resolve(m, phi, R, W, E)
        if n is not None: found.add(n)
    return found

def brute(N0, SV_LIM=10**7):
    """all admissible n <= N0 with D(n) < 0 and D > 0 on all proper prefixes; returns dict e -> list of (n, omega).
    Pruning only by the crude bound: max abundancy of R <= N0/m with primes > P is at most that of the product of
    the consecutive primes after P that fits (ignores admissibility)."""
    import bisect
    B.init_sieve(SV_LIM)
    sv = B.SV
    PR = [q for q in range(5, SV_LIM) if sv[q]]
    res = {}
    stack = [(4, 1, 1, 0)]
    cnt = 0
    def can_reach(i, m, phi):
        # i = index of first prime > P
        num, den, prod = m, phi, 1
        j = i
        while j < len(PR) and prod * PR[j] <= N0 // m:
            prod *= PR[j]; num *= PR[j]; den *= PR[j] - 1; j += 1
            if num > 2 * den: return True
        if j >= len(PR): raise RuntimeError("PR too short")
        return num > 2 * den
    while stack:
        P, m, phi, d = stack.pop()
        i = bisect.bisect_right(PR, P)
        A = 2 * phi - m
        lim = N0 // m
        while True:
            if i >= len(PR): raise RuntimeError("sieve too small")
            p = PR[i]; i += 1
            if p > lim: break
            term = A * (p - 1) < m          # D(mp) < 0
            if not term and not can_reach(bisect.bisect_right(PR, p), m * p, phi * (p - 1)):
                break                        # monotone in p: no larger p works either
            if gcd(m, p - 1) != 1: continue
            n = m * p; ph = phi * (p - 1); cnt += 1
            if term:
                res.setdefault(n - 2 * ph, []).append((n, d + 1))
            else:
                stack.append((p, n, ph, d + 1))
    return res, cnt

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "A":
        N0 = int(float(sys.argv[2])); J = int(sys.argv[3])
        t0 = time.time()
        res, cnt = brute(N0, 5 * 10**7)
        print("brute", N0, "nodes", cnt, "distinct e", len(res), "time %.1f" % (time.time() - t0), flush=True)
        random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
        es = sorted(res)
        K = int(sys.argv[5]) if len(sys.argv) > 5 else 200
        pick = es[:40] + random.sample(es[40:], max(0, min(K - 40, len(es) - 40))) + [1, 3, 5]
        bad = 0; tested = 0; nsol = 0
        for e in pick:
            for wmin in (2, 3):
                want = set(n for (n, w) in res.get(e, []) if w >= wmin)
                tot = B.run(N0, e, wmin, J, 2, 1, 10**6, verbose=False)
                got = solutions(tot, e)
                tested += 1; nsol += len(want)
                if got != want:
                    bad += 1; print("MISMATCH e", e, "wmin", wmin, "want", sorted(want), "got", sorted(got))
        print("PART A N0=%d J=%d: %d (e,wmin) cases, %d brute solutions, mismatches %d, time %.1f" %
              (N0, J, tested, nsol, bad, time.time() - t0))
    elif mode == "B":
        # planted: random descent through the search tree for E=1 parameters, stop at depth >= wmin-1,
        # last prime = largest admissible prime p > P with A (p-1) < m.
        Nexp = int(sys.argv[2]); cnt = int(sys.argv[3]); wmin = int(sys.argv[4]); J = int(sys.argv[5])
        seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
        random.seed(seed)
        N = 10 ** Nexp
        B.setup(N, 1, wmin, J, 10**7)
        made = 0; ok = 0; t0 = time.time(); tries = 0
        while made < cnt and tries < 100000:
            tries += 1
            P, m, phi, d = 4, 1, 1, 0
            n = None
            while True:
                A = 2 * phi - m; r = max(1, wmin - d)
                if r <= 1 and random.random() < 0.5:
                    # terminate: largest admissible prime p in (P, 1 + (m-1)/A]
                    p = (m - 1) // A + 1
                    if p % 2 == 0: p -= 1
                    while p > P and not (B.is_prime(p) and gcd(m, p - 1) == 1): p -= 2
                    if p > P and m * p <= N:
                        n = m * p; e = n - 2 * phi * (p - 1); assert e > 0
                    break
                # children list as in bsearch
                t = m // A; p = max(P, t + 1); kmin = max(r, 2); ch = []
                while len(ch) < 60:
                    p = B.nextprime(p); k = kmin; pk = p ** k; qk = (p - 1) ** k
                    while m * pk <= 2 * phi * qk: k += 1; pk *= p; qk *= p - 1
                    kmin = k
                    if m * pk >= N: break
                    if gcd(m, p - 1) == 1: ch.append(p)
                if not ch: break
                # bias toward small children (like the real tree) but allow large
                p = ch[min(len(ch) - 1, int(random.expovariate(0.4)))]
                P, m, phi, d = p, m * p, phi * (p - 1), d + 1
            if n is None: continue
            made += 1
            Nn = n + random.randrange(0, n)          # bound a bit above n
            tot = B.run(Nn, e, wmin, J, 3, 6, 10**7, verbose=False)
            got = solutions(tot, e)
            if n in got: ok += 1
            else: print("MISSED planted n", n, "e", e, "omega", d + 1, flush=True)
            if made % 10 == 0:
                print("planted", made, "ok", ok, "last n %.3e e %d omega %d nodes %d leaves %d" %
                      (n, e, d + 1, tot.nodes, tot.leaves), "time %.0f" % (time.time() - t0), flush=True)
        print("PART B 1e%d: planted %d found %d (tries %d) time %.0f" % (Nexp, made, ok, tries, time.time() - t0))
