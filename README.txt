Lehmer's totient problem: partial results.

1. Lean (kernel-checked; axioms propext, Classical.choice, Quot.sound only; no sorry / native_decide)
   LehmerBound34.lean   theorem Lehmer.lehmer_gt : n > 1, not prime, phi(n) | n-1  ==>  10^34 < n.
                        Self-contained; ~120 s with Lean v4.33.1 + Mathlib + formal-conjectures (import FormalConjectures.Wikipedia.LehmerTotient).
                        Also contains: multiplier_two (n = 2 phi(n) + 1 unless n has >= 41 prime factors),
                        card_of_three_dvd (3 | n  ==>  >= 61 prime factors), coprime_totient, squarefree, not_dvd_pred.
   LehmerBound30.lean   the same with 10^30 (~44 s).
   LehmerPartial.final.lean   fifteen_le_card_primeFactors (omega(n) >= 15) and lt_of_lehmer (n > 10^23).
   Method: size-bounded search over admissible prime prefixes m (index 2, primes >= 5); the cofactor R = n/m is pinned by
   m R = 1 (mod 2 phi(m)), R <= N/m; each candidate is excluded by gcd(m,R) != 1 or 2^(n-1) != 1 (mod R) (verified modpow);
   large sub-searches are checked in separate defs (checked one after another by the kernel).

2. Computation (C, exact integer arithmetic): no Lehmer number <= 10^52.
   Relies on the kernel-checked reductions above: n = 2 phi(n) + 1 unless omega(n) >= 41 (so n > 10^74),
   3 does not divide n unless omega(n) >= 61, and omega(n) >= 15. Prefixes m with m/phi(m) > 2 are pruned
   (for n = 2 phi(n) + 1 every proper divisor m has m/phi(m) < 2).
   lsearch4.c   search for n <= N with n - 2 phi(n) = 1, n odd squarefree, primes >= 5, >= 15 prime factors;
                pinned leaf R = m^{-1} (mod 2 phi(m)), W = (mR-1)/(2 phi(m)) = phi(R); test 2^W = 1 (mod R).
                10^52 run: ./lsearch4 52 1 15 1000 -2 ... (6 threads, ~8.9 CPU-hours): 19,290,239,085 nodes, 6.40e10 candidates,
                1.28e10 modular exponentiations, 0 survivors  (runC4_52.out).
   runC_44/46/48.out: earlier independent runs (older program lsearch) to 10^44, 10^46, 10^48, all 0 survivors.
   (A 10^50 run with lsearch2/lsearch3 also had 0 survivors; it is superseded by the single clean 10^52 run.)
   bsearch.py   Python reference implementation; Python and C agree exactly (leaves, candidates, loop steps) at 10^30..10^44.
   Validation of lsearch4 itself (the program of the 10^52 run, same parameters J=1000, G=-2):
     cvalidate.py A 22 1000 600 1: brute force of the generalised equation n - 2 phi(n) = e over all admissible n <= 10^22,
       1206 (e, omega_min) cases, 1200 solutions, 0 mismatches   (validate_lsearch4_brute1e22.out)
     cvalidate2.py 48 12 1000 7 10: 12 planted solutions n in [7.8e40, 5.5e46] (omega 15-19), searched from a subtree root:
       12/12 found   (validate_lsearch4_planted.out)
   Earlier versions (lsearch, lsearch2, lsearch3, bsearch.py) passed the same kinds of tests; bvalidate.py is the
   Python brute force.
   Previously published record: no Lehmer number below 10^30 (Pinch, ANTS VII poster, 2006).
The computation is not a formal proof; the Lean bound (10^34) is.

Status (2026-12-06): public. Zenodo DOI: 10.5281/zenodo.24886396
The 10^30 record attribution (Pinch 2006) has not been re-confirmed; the best bound found in a
quick literature search was Cohen-Hagis (1980), n > 10^20. Corrections welcome.
Produced by AI agents (Claude models: Claude Opus 5.5 in Claude Code, parts by Claude Fable 5.2),
run by irreg. Not yet reviewed by a human expert. License: Apache-2.0 (see LICENSE).
