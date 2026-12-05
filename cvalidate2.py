# planted validation of lsearch3 near large N using a subtree root (prefix of the planted n).
import sys, random, subprocess, time, os
from math import gcd
import bvalidate as V
import bsearch as B
LS = './lsearch4'

def run_sub(ex, mant, e, J, root, split, th=1):
    P, m, phi, d = root
    args = [LS, str(ex), str(e), '15', str(J), os.environ.get('CVG', '0'), str(split), str(th), str(mant), '2000000000', '', str(P), str(m), str(phi), str(d)]
    out = subprocess.run(args, capture_output=True, text=True, check=True).stdout
    sols = set(); fin = None
    for line in out.split('\n'):
        w = line.split()
        if not w: continue
        if w[0] == 'SURV':
            mm, ph, R, W = map(int, w[1:5]); n = V.resolve(mm, ph, R, W, e)
            if n is not None: sols.add(n)
        elif w[0] == 'ONE':
            mm, p = int(w[1]), int(w[2])
            if B.is_prime(p): sols.add(mm * p)
        elif w[0] == 'FINAL': fin = line
    return sols, fin

if __name__ == "__main__":
    Nexp = int(sys.argv[1]); cnt = int(sys.argv[2]); J = int(sys.argv[3]); seed = int(sys.argv[4]); d0 = int(sys.argv[5])
    random.seed(seed); N = 10 ** Nexp; wmin = 15
    B.setup(N, 1, wmin, J, 10**7)
    made = ok = tries = 0; t0 = time.time()
    while made < cnt and tries < 10**5:
        tries += 1
        P, m, phi, d = 4, 1, 1, 0; path = [(4, 1, 1, 0)]; n = None
        while True:
            A = 2 * phi - m; r = max(1, wmin - d)
            if r <= 1:
                p = (m - 1) // A + 1
                if p % 2 == 0: p -= 1
                while p > P and not (B.is_prime(p) and gcd(m, p - 1) == 1): p -= 2
                if p > P and N // 10**8 <= m * p <= N and random.random() < 0.7:
                    n = m * p; e = n - 2 * phi * (p - 1); break
            t = m // A; p = max(P, t + 1); kmin = max(r, 2); ch = []
            while len(ch) < 200:
                p = B.nextprime(p); k = kmin; pk = p ** k; qk = (p - 1) ** k
                while m * pk <= 2 * phi * qk: k += 1; pk *= p; qk *= p - 1
                kmin = k
                if m * pk >= N: break
                if gcd(m, p - 1) == 1: ch.append(p)
            if not ch: break
            u = random.random()
            p = ch[0] if u < 0.6 else (random.choice(ch) if u < 0.8 else ch[min(len(ch) - 1, int(random.expovariate(0.3)))])
            P, m, phi, d = p, m * p, phi * (p - 1), d + 1; path.append((P, m, phi, d))
        if n is None or e >= 2 ** 100 or len(path) <= d0: continue
        made += 1
        root = path[d0]
        s = str(n + random.randrange(0, n // 1000 + 1)); ex = max(0, len(s) - 18); mant = -(-int(s) // 10 ** ex)
        got, fin = run_sub(ex, mant, e, J, root, d0 + 3, 6)
        if n in got: ok += 1
        else: print("MISSED", n, e, root, fin, flush=True)
        print("planted", made, "ok", ok, "n %.3e omega %d e %.2e" % (n, len(path), e), (fin or '')[:160], "t %.0f" % (time.time() - t0), flush=True)
    print("C3 PART B-sub 1e%d: planted %d found %d (tries %d)" % (Nexp, made, ok, tries))
