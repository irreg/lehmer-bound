# size-bounded exhaustive search for n <= N with n - 2*phi(n) = E  (E=1: Lehmer numbers of index 2),
# n odd squarefree, all prime factors >= 5, C-sequence (gcd(n, phi(n)) = 1), at least WMIN prime factors,
# every proper prefix m (product of the smallest primes) has D(m) = 2 phi(m) - m > 0.
# Pinned leaf: n = m R  =>  R = E * m^{-1} (mod 2 phi(m)),  phi(R) = W = (m R - E) / (2 phi(m)),  so
#   2^W = 1 (mod R) is necessary (Euler; R odd).  A prefix is a leaf when the AP has <= J candidates R <= N/m.
# usage: bsearch.py N E WMIN J DEPTH NPROC [SIEVE]
import sys, math, time, os
from math import gcd, isqrt
from multiprocessing import Pool
sys.setrecursionlimit(100000)

SMALLP = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def is_prime(n):
    if n < 2: return False
    for q in SMALLP:
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in SMALLP:          # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    if n >= 3317044064679887385961981:
        raise RuntimeError("is_prime: out of deterministic range")
    return True

S = 10**7
SV = None
def init_sieve(s):
    global S, SV
    if SV is not None and S == s: return
    S = s
    sv = bytearray([1]) * S
    sv[0] = sv[1] = 0
    for i in range(2, isqrt(S) + 1):
        if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
    SV = sv

def nextprime(p):
    if p + 1 < S:
        q = SV.find(1, p + 1)
        if q >= 0: return q
        p = S - 1
    q = p + 1
    if q % 2 == 0: q += 1
    while not is_prime(q): q += 2
    return q

PRIMES_1000 = None
def qprod(P):
    # product of all primes <= min(P, 1000)
    r = 1
    for q in PRIMES_1000:
        if q > P: break
        r *= q
    return r

class St:
    def __init__(self):
        self.nodes = 0; self.leaves = 0; self.cands = 0; self.mods = 0; self.loop = 0
        self.maxp = 0; self.one = 0; self.sols = []; self.surv = []; self.tasks = []
    def add(self, o):
        for k in ('nodes', 'leaves', 'cands', 'mods', 'loop', 'one'):
            setattr(self, k, getattr(self, k) + getattr(o, k))
        self.maxp = max(self.maxp, o.maxp); self.sols += o.sols; self.surv += o.surv

N = E = WMIN = J = 0
G = 0.0
QCACHE = {}

def node(P, m, phi, d, st, split):
    """prefix m = product of primes, largest P; phi = phi(m); d = number of primes; D(m) > 0 assumed."""
    st.nodes += 1
    M2 = 2 * phi
    A = M2 - m
    assert A > 0
    r = max(1, WMIN - d)           # primes still needed in R = n/m
    Rmax = N // m
    if Rmax < 2: return
    # ---- pinned leaf
    R0 = (E * pow(m, -1, M2)) % M2 if M2 > 1 else 0
    Rlo = max(2, (P + 2) ** r)
    first = R0 if R0 >= Rlo else R0 + ((Rlo - R0 + M2 - 1) // M2) * M2
    c = (Rmax - first) // M2 + 1 if first <= Rmax else 0
    leaf = d >= 1 and c <= J
    if d >= 1 and not leaf and G > 0 and c <= 10**9:
        # adaptive: leaf if c <= G * (estimated number of loop steps)
        A_ = A; L = max(P, m // A_ + 1); k = max(r, 2)
        while m * L ** k <= M2 * (L - 1) ** k: k += 1
        if m * L ** k < N:
            phi_ = (N / m) ** (1.0 / k)
            est = (phi_ - L) / math.log(max(phi_, 3.0))
            leaf = c <= G * est
        else:
            leaf = True
    if leaf:
        st.leaves += 1; st.cands += c
        Q = QCACHE.get(P)
        if Q is None:
            Q = qprod(P); QCACHE[P] = Q
        tw = 1 << r
        R = first
        while R <= Rmax:
            W = (m * R - E) // M2
            if W < R and W % tw == 0 and gcd(R, Q) == 1 and gcd(W, m) == 1:
                st.mods += 1
                if pow(2, W, R) == 1:
                    st.surv.append((m, phi, R, W))
            R += M2
        return
    if split is not None and d == split:
        st.tasks.append((P, m, phi, d)); return
    # ---- one-prime completion: R = p prime, A (p-1) = m - E
    if r <= 1 and m > E and (m - E) % A == 0:
        p = 1 + (m - E) // A
        if p > P and m * p <= N and is_prime(p) and gcd(m, p - 1) == 1:
            st.one += 1
            st.sols.append((m * p, m, p))
    # ---- loop over the smallest prime p of R, R has K >= 2 primes (p not last): D(m p) > 0
    t = m // A
    p = max(P, t + 1)
    kmin = max(r, 2)
    while True:
        p = nextprime(p)
        k = kmin
        pk = p ** k; qk = (p - 1) ** k
        while m * pk <= M2 * qk:
            k += 1; pk *= p; qk *= (p - 1)
        kmin = k
        if m * pk >= N: break
        st.loop += 1
        if p > st.maxp: st.maxp = p
        if gcd(m, p - 1) == 1:
            node(p, m * p, phi * (p - 1), d + 1, st, split)

def work(task):
    st = St()
    P, m, phi, d = task
    node(P, m, phi, d, st, None)
    return st

def setup(n_, e_, wmin_, j_, sieve_, g_=0.0):
    global N, E, WMIN, J, PRIMES_1000, G
    N, E, WMIN, J, G = n_, e_, wmin_, j_, g_
    init_sieve(sieve_)
    PRIMES_1000 = [q for q in range(2, 1001) if SV[q]]

def run(n_, e_, wmin_, j_, depth, nproc, sieve_=10**7, verbose=True, root=(4, 1, 1, 0), g_=0.0):
    setup(n_, e_, wmin_, j_, sieve_, g_)
    t0 = time.time()
    st0 = St()
    node(*root, st0, depth)
    tasks = st0.tasks
    if verbose: print("tasks", len(tasks), "top nodes", st0.nodes, flush=True)
    tot = St(); tot.add(st0)
    if nproc <= 1:
        for tk in tasks: tot.add(work(tk))
    else:
        with Pool(nproc, initializer=setup, initargs=(n_, e_, wmin_, j_, sieve_, g_)) as pool:
            done = 0
            for st in pool.imap_unordered(work, tasks, chunksize=1):
                tot.add(st); done += 1
                if verbose and (done % max(1, len(tasks) // 20) == 0 or st.sols):
                    print(done, len(tasks), "nodes %d leaves %d cands %d mods %d loop %d maxp %d" %
                          (tot.nodes, tot.leaves, tot.cands, tot.mods, tot.loop, tot.maxp),
                          "sols", len(tot.sols), "surv", len(tot.surv), round(time.time() - t0), flush=True)
    tot.time = time.time() - t0
    return tot

if __name__ == "__main__":
    a = sys.argv[1]
    if 'e' in a:
        mant, ex = a.split('e'); n_ = int(mant) * 10 ** int(ex)     # exact, e.g. 1e40 -> 10**40
    else:
        n_ = int(a)
    e_ = int(sys.argv[2]); wmin_ = int(sys.argv[3]); j_ = int(sys.argv[4])
    depth = int(sys.argv[5]); nproc = int(sys.argv[6])
    sieve_ = int(float(sys.argv[7])) if len(sys.argv) > 7 else 10**7
    g_ = float(sys.argv[8]) if len(sys.argv) > 8 else 0.0
    tot = run(n_, e_, wmin_, j_, depth, nproc, sieve_, g_=g_)
    print("G=%g" % g_, "FINAL N=%s E=%d WMIN=%d J=%d nodes %d leaves %d cands %d mods %d loop %d one %d maxp %d time %.1f" %
          (sys.argv[1], e_, wmin_, j_, tot.nodes, tot.leaves, tot.cands, tot.mods, tot.loop, tot.one, tot.maxp, tot.time))
    print("SOLUTIONS", tot.sols)
    print("SURVIVORS", len(tot.surv), tot.surv[:50])
