import FormalConjectures.Wikipedia.LehmerTotient
import Mathlib

/-!
# Lehmer's totient problem: every Lehmer number exceeds `10^34` (kernel-checked)

`Lehmer.lehmer_gt` : for `n > 1`, not prime, with `φ(n) ∣ n - 1`, `10^34 < n`.
Method: size-bounded search over admissible prime prefixes `m` (index 2, primes `≥ 5`), where the
cofactor `R = n / m` is pinned by `m R ≡ 1 (mod 2 φ(m))`, `R ≤ N / m`; few-candidate prefixes become
leaves, each candidate excluded by `gcd(m, R) ≠ 1` or `2 ^ (n - 1) ≢ 1 (mod R)` (verified modpow).
Large sub-searches are checked in separate `def`s (checked one after another by the kernel) and
enter the main search through a cache of verified prefixes.
-/

namespace Lehmer

theorem coprime_totient {n : ℕ} (hn : 1 ≤ n) (h : n.totient ∣ n - 1) :
    n.Coprime n.totient := by
  apply Nat.dvd_one.mp
  have hleft := Nat.gcd_dvd_left n n.totient
  have hright := (Nat.gcd_dvd_right n n.totient).trans h
  have he := Nat.dvd_sub hleft hright
  rwa [show n - (n - 1) = 1 by omega] at he

theorem squarefree {n : ℕ} (hn : 1 ≤ n) (h : n.totient ∣ n - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hc := coprime_totient hn h
  have h1 : p ∣ n := (dvd_mul_right p p).trans hpp
  have h2 : p ∣ n.totient := by
    have : p ∣ (p ^ (1 + 1)).totient := by
      rw [Nat.totient_prime_pow_succ hp, pow_one]; exact dvd_mul_right p (p - 1)
    exact this.trans (Nat.totient_dvd_of_dvd (by simpa [pow_two] using hpp))
  exact hp.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd h1 h2))

theorem not_dvd_pred {n p q : ℕ} (hn : 1 ≤ n) (h : n.totient ∣ n - 1) (hp : p.Prime)
    (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ p ∣ q - 1 := by
  intro hd
  have hc := coprime_totient hn h
  have h2 : p ∣ n.totient := by
    have : p ∣ q.totient := by simpa [Nat.totient_prime hq] using hd
    exact this.trans (Nat.totient_dvd_of_dvd hqn)
  exact hp.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hpn h2))

theorem odd {n : ℕ} (hn : 2 < n) (h : n.totient ∣ n - 1) : ¬ 2 ∣ n := by
  intro h2
  have he : 2 ∣ n.totient := (Nat.totient_even hn).two_dvd
  have := he.trans h
  omega

theorem totient_eq_prod {n : ℕ} (hs : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have h := Nat.totient_eq_div_primeFactors_mul n
  rw [Nat.prod_primeFactors_of_squarefree hs, Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul] at h
  exact h

theorem two_totient_lt {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : n.totient ∣ n - 1) :
    2 * n.totient < n := by
  obtain ⟨k, hk⟩ := h
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  rcases k with _ | _ | k
  · omega
  · exfalso; apply hc
    exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)
  · have : n - 1 = n.totient * k + 2 * n.totient := by rw [hk]; ring
    omega

/-- If `3 ∣ n` then `φ(n) ≡ 2 (mod 3)`. -/
theorem totient_mod_three {n : ℕ} (hn : 1 < n) (h : n.totient ∣ n - 1) (h3 : 3 ∣ n) :
    n.totient % 3 = 2 := by
  have hs := squarefree hn.le h
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, by omega⟩
  rw [totient_eq_prod hs, ← Finset.mul_prod_erase _ _ h3m, Nat.mul_mod, Finset.prod_nat_mod]
  have : ∀ p ∈ n.primeFactors.erase 3, (p - 1) % 3 = 1 := by
    intro p hp
    obtain ⟨hne, hpm⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpn := Nat.dvd_of_mem_primeFactors hpm
    have h1 : ¬ 3 ∣ p - 1 := not_dvd_pred hn.le h Nat.prime_three hpp h3 hpn
    have h0 : ¬ 3 ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd).symm
    have := hpp.two_le
    omega
  rw [Finset.prod_congr rfl this]
  simp

/-- If `3 ∣ n` then the multiplier is `≡ 1 (mod 3)`, hence at least 4. -/
theorem four_totient_lt {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : n.totient ∣ n - 1)
    (h3 : 3 ∣ n) : 4 * n.totient < n := by
  have hm := totient_mod_three hn h h3
  have h2 := two_totient_lt hn hc h
  obtain ⟨k, hk⟩ := h
  have hkm : (n.totient * k) % 3 = 2 := by omega
  rw [Nat.mul_mod, hm] at hkm
  have hk1 : k % 3 = 1 := by omega
  have hk4 : 4 ≤ k := by
    by_contra hlt
    push Not at hlt
    interval_cases k <;> omega
  have : n.totient * 4 ≤ n.totient * k := Nat.mul_le_mul_left _ hk4
  omega


theorem prune_ok (c lo num den j : ℕ) (hlo : 2 ≤ lo)
    (hpr : num * lo ^ j ≤ c * den * (lo - 1) ^ j) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ lo ≤ p) (hcard : T.card ≤ j) :
    num * ∏ p ∈ T, p ≤ c * den * ∏ p ∈ T, (p - 1) := by
  have hB : (∏ p ∈ T, p) * (lo - 1) ^ T.card ≤ (∏ p ∈ T, (p - 1)) * lo ^ T.card := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have := (hT p hp).2
    obtain ⟨a, rfl⟩ : ∃ a, lo = a + 1 := ⟨lo - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard
  have hle : (lo - 1) ^ d ≤ lo ^ d := Nat.pow_le_pow_left (by omega) d
  have h1 : num * (∏ p ∈ T, p) * (lo - 1) ^ j ≤ c * den * (∏ p ∈ T, (p - 1)) * (lo - 1) ^ j := by
    calc num * (∏ p ∈ T, p) * (lo - 1) ^ j
        = num * ((∏ p ∈ T, p) * (lo - 1) ^ T.card) * (lo - 1) ^ d := by rw [hd, pow_add]; ring
      _ ≤ num * ((∏ p ∈ T, (p - 1)) * lo ^ T.card) * lo ^ d := by gcongr
      _ = (num * lo ^ j) * ∏ p ∈ T, (p - 1) := by rw [hd, pow_add]; ring
      _ ≤ (c * den * (lo - 1) ^ j) * ∏ p ∈ T, (p - 1) := by gcongr
      _ = c * den * (∏ p ∈ T, (p - 1)) * (lo - 1) ^ j := by ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))

/-- small primes up to 283: an exact compositeness test below 80000 -/
def smalls : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]

def comp (x : ℕ) : Bool := smalls.any (fun d => x % d == 0 && x != d)

theorem comp_false {x : ℕ} (hp : x.Prime) : comp x = false := by
  unfold comp
  rw [List.any_eq_false]
  intro d hd
  have hd1 : d ≠ 1 := by
    have : ∀ d ∈ smalls, d ≠ 1 := by decide
    exact this d hd
  by_cases hld : x = d
  · simp [hld]
  · have : ¬ d ∣ x := fun hdvd => by
      rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · exact hd1 h
      · exact hld h.symm
    have : x % d ≠ 0 := fun h0 => this (Nat.dvd_of_mod_eq_zero h0)
    simp [this]

/-- the bound up to which the prime list is complete -/
def NN : ℕ := 20000

set_option maxRecDepth 100000 in
/-- all primes in `[5, NN)` -/
def PL : List ℕ := [
  5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
  677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
  823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
  1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399,
  1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531,
  1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667,
  1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
  1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997,
  1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
  2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441,
  2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633,
  2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753,
  2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917,
  2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089,
  3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449,
  3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583,
  3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
  3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917,
  3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079,
  4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243,
  4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597,
  4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783,
  4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951,
  4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101,
  5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297,
  5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471,
  5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647,
  5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807,
  5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981,
  5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151,
  6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317,
  6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491,
  6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689,
  6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
  6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013,
  7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213,
  7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433,
  7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577,
  7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741,
  7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933,
  7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123,
  8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297,
  8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521,
  8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689,
  8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839,
  8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029,
  9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209,
  9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397,
  9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547,
  9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743,
  9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907,
  9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111,
  10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289,
  10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477,
  10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667,
  10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867,
  10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071,
  11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261,
  11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467,
  11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681,
  11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863,
  11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041,
  12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239,
  12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413,
  12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577,
  12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757,
  12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953,
  12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127,
  13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327,
  13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523,
  13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711,
  13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901,
  13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087,
  14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341,
  14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537,
  14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717,
  14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869,
  14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083,
  15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269,
  15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427,
  15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629,
  15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791,
  15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991,
  16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189,
  16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417,
  16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619,
  16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829,
  16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021,
  17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207,
  17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401,
  17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581,
  17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791,
  17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981,
  17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169,
  18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341,
  18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523,
  18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773,
  18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031,
  19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237,
  19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429,
  19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583,
  19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813,
  19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997]

/-- `cover f x cs`: every `x' ∈ [x, x+f)` is the next element of `cs` or visibly composite. -/
def cover : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | f + 1, x, [] => comp x && cover f (x + 1) []
  | f + 1, x, c :: cs => if x = c then cover f (x + 1) cs else comp x && cover f (x + 1) (c :: cs)

theorem cover_sound : ∀ (f x : ℕ) (cs : List ℕ), cover f x cs = true →
    ∀ p, p.Prime → x ≤ p → p < x + f → p ∈ cs := by
  intro f
  induction f with
  | zero => intro x cs _ p _ h1 h2; omega
  | succ f ih =>
    intro x cs hc p hp h1 h2
    cases cs with
    | nil =>
      simp only [cover, Bool.and_eq_true] at hc
      by_cases hpx : p = x
      · subst hpx; rw [comp_false hp] at hc; exact absurd hc.1 (by simp)
      · exact ih (x + 1) [] hc.2 p hp (by omega) (by omega)
    | cons c cs =>
      simp only [cover] at hc
      split at hc
      · next hxc =>
        by_cases hpx : p = x
        · rw [hpx, hxc]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (x + 1) cs hc p hp (by omega) (by omega))
      · simp only [Bool.and_eq_true] at hc
        by_cases hpx : p = x
        · subst hpx; rw [comp_false hp] at hc; exact absurd hc.1 (by simp)
        · exact ih (x + 1) (c :: cs) hc.2 p hp (by omega) (by omega)

def good (N : ℕ) : List ℕ → Prop
  | [] => True
  | p :: cs => 2 ≤ p ∧ p < N ∧ (∀ q ∈ cs, p < q) ∧ good N cs

def okB (N : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => decide (2 ≤ a) && decide (a < N)
  | a :: b :: t => decide (2 ≤ a) && decide (a < b) && okB N (b :: t)

theorem good_of_okB (N : ℕ) : ∀ cs : List ℕ, okB N cs = true → good N cs := by
  intro cs
  induction cs with
  | nil => intro _; trivial
  | cons a t ih =>
    intro h
    cases t with
    | nil =>
      simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2, by simp, trivial⟩
    | cons b t =>
      simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
      have hg := ih h.2
      obtain ⟨hb2, hbN, hbq, hgt⟩ := hg
      refine ⟨h.1.1, by omega, ?_, ⟨hb2, hbN, hbq, hgt⟩⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h.1.2
      · have := hbq q hq'; omega

theorem early_ok (m φ : ℕ) (hφ : 0 < φ) (h : 2 * φ ≤ m) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) (hne : T.Nonempty) :
    m * ∏ p ∈ T, p ≠ 2 * φ * (∏ p ∈ T, (p - 1)) + 1 := by
  have hlt : ∏ p ∈ T, (p - 1) < ∏ p ∈ T, p := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro p hp; have := (hT p hp).two_le; omega
    · intro p hp; have := (hT p hp).two_le; omega
    · exact hne
  have h1 : 2 * φ * ((∏ p ∈ T, (p - 1)) + 1) ≤ m * ∏ p ∈ T, p := Nat.mul_le_mul h hlt
  have h2 : 2 * φ * ((∏ p ∈ T, (p - 1)) + 1) = 2 * φ * (∏ p ∈ T, (p - 1)) + 2 * φ := by ring
  omega


theorem NN_two : 2 ≤ NN := by unfold NN; norm_num

theorem pow_card_le (lo : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, lo ≤ p) :
    lo ^ T.card ≤ ∏ p ∈ T, p := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' hT


/-- abundancy bound by verified branch and bound over a sorted candidate list. -/
def achk (c N : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], num, den, j => decide (num * N ^ j ≤ c * den * (N - 1) ^ j)
  | p :: cs, num, den, j =>
    if num * p ^ j ≤ c * den * (p - 1) ^ j then true else
    match j with
    | 0 => false
    | j + 1 =>
      (Nat.gcd num (p - 1) != 1 || achk c N cs (num * p) (den * (p - 1)) j) &&
        achk c N cs num den (j + 1)

theorem achk_sound (c N : ℕ) (hN : 2 ≤ N) : ∀ (cs : List ℕ) (num den j : ℕ), good N cs →
    achk c N cs num den j = true →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ (p ∈ cs ∨ N ≤ p)) → T.card ≤ j →
      (∀ p ∈ T, Nat.Coprime num (p - 1)) → (∀ p ∈ T, ∀ q ∈ T, ¬ p ∣ q - 1) →
      num * ∏ p ∈ T, p ≤ c * den * ∏ p ∈ T, (p - 1) := by
  intro cs
  induction cs with
  | nil =>
    intro num den j _ hchk T hT hcard hcomp hadm
    have hpr : num * N ^ j ≤ c * den * (N - 1) ^ j := by simpa [achk] using hchk
    exact prune_ok c N num den j hN hpr T
      (fun p hp => ⟨(hT p hp).1, by
        rcases (hT p hp).2 with h | h
        · simp at h
        · exact h⟩) hcard
  | cons c0 cs ih =>
    intro num den j hgood hchk T hT hcard hcomp hadm
    obtain ⟨hc2, hcN, hcq, hgcs⟩ := hgood
    unfold achk at hchk
    split at hchk
    · next hpr =>
      exact prune_ok c c0 num den j hc2 hpr T
        (fun p hp => ⟨(hT p hp).1, by
          rcases (hT p hp).2 with h | h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact le_rfl
            · exact (hcq p h').le
          · omega⟩) hcard
    · cases j with
      | zero => simp at hchk
      | succ j =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
        obtain ⟨h1, h2⟩ := hchk
        by_cases hq : c0 ∈ T
        · have hcp := (hT c0 hq).1
          have hg : Nat.gcd num (c0 - 1) = 1 := hcomp c0 hq
          have h1' : achk c N cs (num * c0) (den * (c0 - 1)) j = true := by
            rcases h1 with h1 | h1
            · simp [hg] at h1
            · exact h1
          have := ih (num * c0) (den * (c0 - 1)) j hgcs h1' (T.erase c0)
            (by
              intro p hp
              obtain ⟨hne, hpT⟩ := Finset.mem_erase.mp hp
              refine ⟨(hT p hpT).1, ?_⟩
              rcases (hT p hpT).2 with h | h
              · rcases List.mem_cons.mp h with h' | h'
                · exact absurd h' hne
                · exact Or.inl h'
              · exact Or.inr h)
            (by rw [Finset.card_erase_of_mem hq]; omega)
            (by
              intro p hp
              obtain ⟨hne, hpT⟩ := Finset.mem_erase.mp hp
              exact Nat.Coprime.mul_left (hcomp p hpT)
                ((Nat.Prime.coprime_iff_not_dvd hcp).mpr (hadm c0 hq p hpT)))
            (by
              intro p hp q hq'
              exact hadm p (Finset.mem_erase.mp hp).2 q (Finset.mem_erase.mp hq').2)
          rw [← Finset.mul_prod_erase T _ hq, ← Finset.mul_prod_erase T (fun p => p - 1) hq]
          calc num * (c0 * ∏ x ∈ T.erase c0, x) = num * c0 * ∏ x ∈ T.erase c0, x := by ring
            _ ≤ c * (den * (c0 - 1)) * ∏ p ∈ T.erase c0, (p - 1) := this
            _ = c * den * ((c0 - 1) * ∏ x ∈ T.erase c0, (x - 1)) := by ring
        · exact ih num den (j + 1) hgcs h2 T
            (by
              intro p hp
              refine ⟨(hT p hp).1, ?_⟩
              rcases (hT p hp).2 with h | h
              · rcases List.mem_cons.mp h with h' | h'
                · exact absurd (h' ▸ hp) hq
                · exact Or.inl h'
              · exact Or.inr h)
            hcard hcomp hadm


/- ### Size-bounded search with pinned leaves (opus)

For a prefix `(m, φ)` and a sorted candidate list `cs`, `bl N J NN cs m φ k` certifies that no admissible
set `T` of at least two primes (each in `cs` or `≥ NN`) gives `n = m ∏ T ≤ N` with
`n = 2 φ ∏ (p - 1) + 1` and `2 ^ (n - 1) ≡ 1 (mod n)`.
A prefix whose cofactor `R = ∏ T` is pinned (`m R ≡ 1 (mod 2φ)`, `R ≤ N / m`) to few values becomes a
leaf: each candidate `x` is excluded by `2 ^ (m x - 1) ≢ 1 (mod x)`.
The executable parts use the kernel-accelerated primitives (`Nat.mul`, `Nat.ble`, ...) directly. -/

theorem r_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem r_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem r_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem r_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem r_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem r_pow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem r_beq_false (a b : ℕ) : (Nat.beq a b = false) = ¬ (a = b) := by
  rw [← Nat.beq_eq, Bool.not_eq_true]

/-- modular exponentiation with 8-bit windows and fuel -/
def pmw : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => Nat.mod 1 m
  | f + 1, b, e, m =>
    bif Nat.beq e 0 then Nat.mod 1 m else
      Nat.mod (Nat.mul (Nat.mod (Nat.pow b (Nat.land e 255)) m)
        (pmw f (Nat.mod (Nat.pow b 256) m) (Nat.shiftRight e 8) m)) m

theorem pmw_eq : ∀ (f b e m : ℕ), e < 256 ^ f → pmw f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this; simp [pmw, r_mod]
  | succ f ih =>
    intro b e m he
    unfold pmw
    rw [Bool.cond_eq_ite]
    split
    · next h0 =>
      have : e = 0 := by simpa using h0
      subst this; simp [r_mod]
    · next h0 =>
      have hland : Nat.land e 255 = e % 256 := by
        have := Nat.and_two_pow_sub_one_eq_mod e 8
        simpa using this
      have hsr : Nat.shiftRight e 8 = e / 256 := by
        have := Nat.shiftRight_eq_div_pow e 8
        simpa using this
      have he2 : e / 256 < 256 ^ f := by
        rw [pow_succ] at he; omega
      rw [hland, hsr, ih _ _ _ he2]
      simp only [r_mod, r_mul, r_pow]
      have hsplit : b ^ e = b ^ (e % 256) * (b ^ 256) ^ (e / 256) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hsplit, Nat.mul_mod (b ^ (e % 256)) ((b ^ 256) ^ (e / 256)) m,
        Nat.pow_mod (b ^ 256) (e / 256) m]

/-- prune with a carried exponent: returns `0` (prune) or the next safe start exponent -/
def prK2 (N m φ p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2
  | f + 1, k =>
    bif Nat.ble (Nat.mul m (Nat.pow p k)) N then
      (bif Nat.ble (Nat.mul m (Nat.pow p k)) (Nat.mul (Nat.mul 2 φ) (Nat.pow (Nat.sub p 1) k))
        then prK2 N m φ p f (Nat.add k 1) else k)
    else 0

/-- `InvK m φ lo k`: below exponent `k`, sets of primes `≥ lo` are not abundant enough -/
def InvK (m φ lo k : ℕ) : Prop := ∀ K, 2 ≤ K → K < k → m * lo ^ K ≤ 2 * φ * (lo - 1) ^ K

theorem invK_mono {m φ lo lo' k : ℕ} (h1 : 1 ≤ lo) (hle : lo ≤ lo') (h : InvK m φ lo k) :
    InvK m φ lo' k := by
  intro K h2 hK
  have hb := h K h2 hK
  have hx : lo' * (lo - 1) ≤ lo * (lo' - 1) := by
    obtain ⟨a, rfl⟩ : ∃ a, lo = a + 1 := ⟨lo - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, lo' = b + 1 := ⟨lo' - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hxK : lo' ^ K * (lo - 1) ^ K ≤ lo ^ K * (lo' - 1) ^ K := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hx K
  have hpos : 0 < (lo - 1) ^ K ∨ lo = 1 := by
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · right; omega
    · left; exact Nat.pow_pos (by omega)
  rcases hpos with hpos | hlo
  · apply Nat.le_of_mul_le_mul_right _ hpos
    calc m * lo' ^ K * (lo - 1) ^ K = m * (lo' ^ K * (lo - 1) ^ K) := by ring
      _ ≤ m * (lo ^ K * (lo' - 1) ^ K) := Nat.mul_le_mul_left m hxK
      _ = (m * lo ^ K) * (lo' - 1) ^ K := by ring
      _ ≤ (2 * φ * (lo - 1) ^ K) * (lo' - 1) ^ K := Nat.mul_le_mul_right _ hb
      _ = 2 * φ * (lo' - 1) ^ K * (lo - 1) ^ K := by ring
  · subst hlo
    have : m * 1 ^ K ≤ 2 * φ * 0 ^ K := by simpa using hb
    rw [zero_pow (by omega), Nat.mul_zero, one_pow, Nat.mul_one] at this
    have hm0 : m = 0 := by omega
    subst hm0; simp

theorem prK2_sound (N m φ p : ℕ) (hp : 1 ≤ p) : ∀ (f k : ℕ), 1 ≤ k → InvK m φ p k →
    (prK2 N m φ p f k = 0 → ∀ K, 2 ≤ K → N < m * p ^ K ∨ m * p ^ K ≤ 2 * φ * (p - 1) ^ K) ∧
    InvK m φ p (prK2 N m φ p f k) := by
  intro f
  induction f with
  | zero =>
    intro k _ _
    refine ⟨fun h => by simp [prK2] at h, ?_⟩
    simp only [prK2]; intro K h2 hK; omega
  | succ f ih =>
    intro k hk1 hinv
    unfold prK2
    simp only [Bool.cond_eq_ite, Nat.ble_eq, r_mul, r_pow, r_sub, r_add]
    split
    · next h1 =>
      split
      · next h2 =>
        have hinv' : InvK m φ p (k + 1) := by
          intro K hK2 hK
          rcases Nat.lt_or_ge K k with hlt | hge
          · exact hinv K hK2 hlt
          · have : K = k := by omega
            subst this; omega
        exact ih (k + 1) (by omega) hinv'
      · exact ⟨fun h => by omega, hinv⟩
    · next h1 =>
      refine ⟨fun _ K h2 => ?_, fun K h2 hK => by omega⟩
      rcases Nat.lt_or_ge K k with hlt | hge
      · right; exact hinv K h2 hlt
      · left
        exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hge))

theorem prK2_excl (N m φ p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hinv : InvK m φ p k)
    (h : prK2 N m φ p 200 k = 0)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ p ≤ q) (hcard : 2 ≤ T.card) (hN : m * ∏ q ∈ T, q ≤ N) :
    m * ∏ q ∈ T, q ≠ 2 * φ * (∏ q ∈ T, (q - 1)) + 1 := by
  rcases (prK2_sound N m φ p (by omega) 200 k hk hinv).1 h T.card hcard with h1 | h1
  · have := pow_card_le p T (fun q hq => (hT q hq).2)
    have := Nat.mul_le_mul_left m this
    omega
  · have := prune_ok 2 p m φ T.card hp h1 T hT le_rfl
    omega

/-- the leaf: every `x ≡ x0 (mod M2)` with `x0 ≤ x ≤ N / m` has `2 ^ (m x - 1) ≢ 1 (mod x)` -/
def lr (N m M2 : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt (Nat.div N m) x
  | f + 1, x =>
    bif Nat.blt (Nat.div N m) x then true else
      (!(Nat.beq (Nat.gcd m x) 1) || !(Nat.beq (pmw 16 2 (Nat.sub (Nat.mul m x) 1) x) 1)) &&
        lr N m M2 f (Nat.add x M2)

theorem lr_sound (N m M2 : ℕ) : ∀ (f x : ℕ), lr N m M2 f x = true →
    ∀ y, x ≤ y → y ≤ N / m → y % M2 = x % M2 → Nat.gcd m y ≠ 1 ∨ pmw 16 2 (m * y - 1) y ≠ 1 := by
  intro f
  induction f with
  | zero =>
    intro x h y h1 h2 _
    simp only [lr, Nat.blt_eq, r_div] at h; omega
  | succ f ih =>
    intro x h y h1 h2 h3
    unfold lr at h
    simp only [Bool.cond_eq_ite, Nat.blt_eq, r_div, r_add, r_sub, r_mul] at h
    split at h
    · omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', r_beq_false] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · have hy : x + M2 ≤ y := by
          have := Nat.div_add_mod y M2
          have := Nat.div_add_mod x M2
          have hq : x / M2 < y / M2 := by
            by_contra hc
            push Not at hc
            have : M2 * (y / M2) ≤ M2 * (x / M2) := Nat.mul_le_mul_left M2 hc
            omega
          have : M2 * (x / M2 + 1) ≤ M2 * (y / M2) := Nat.mul_le_mul_left M2 hq
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        exact ih (x + M2) h.2 y hy h2 (by rw [h3, Nat.add_mod_right])

/-- one-prime completion `T = {q}`: then `(2φ - m) q = 2φ - 1`. -/
def oneOkQ (N NN : ℕ) (cs : List ℕ) (m r q : ℕ) : Bool :=
  !(Nat.beq r 0) || Nat.blt q (cs.headD NN) || Nat.blt N (Nat.mul m q) ||
  !(Nat.beq (Nat.gcd m (Nat.sub q 1)) 1) ||
  (Nat.blt q NN && !(cs.contains q)) || !(Nat.beq (pmw 16 2 (Nat.sub q 1) q) 1)

def oneOk (N NN : ℕ) (cs : List ℕ) (m φ : ℕ) : Bool :=
  oneOkQ N NN cs m (Nat.mod (Nat.sub (Nat.mul 2 φ) 1) (Nat.sub (Nat.mul 2 φ) m))
    (Nat.div (Nat.sub (Nat.mul 2 φ) 1) (Nat.sub (Nat.mul 2 φ) m))

theorem fermat2 {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) : 2 ^ (q - 1) % q = 1 := by
  have hc : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hq] at this
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

theorem head_le_of_good (NN : ℕ) : ∀ (cs : List ℕ), good NN cs → ∀ q, (q ∈ cs ∨ NN ≤ q) →
    cs.headD NN ≤ q := by
  intro cs hg q hq
  cases cs with
  | nil =>
    simp only [List.headD_nil]
    rcases hq with h | h
    · simp at h
    · exact h
  | cons a t =>
    simp only [List.headD_cons]
    obtain ⟨_, haN, hat, _⟩ := hg
    rcases hq with h | h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact le_rfl
      · exact (hat q h').le
    · omega

theorem oneOk_sound (N NN : ℕ) (hN128 : N < 2 ^ 128) (cs : List ℕ) (hg : good NN cs) (m φ : ℕ)
    (hlt : m < 2 * φ)
    (h : oneOk N NN cs m φ = true) (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (hmem : q ∈ cs ∨ NN ≤ q)
    (hcop : Nat.Coprime m (q - 1)) (hN : m * q ≤ N) (heq : m * q = 2 * φ * (q - 1) + 1) : False := by
  have hA : (2 * φ - m) * q = 2 * φ - 1 := by
    have h1 : 2 * φ * (q - 1) + 2 * φ = 2 * φ * q := by
      rw [← Nat.mul_add_one]; congr 1; omega
    rw [Nat.sub_mul]
    omega
  have hApos : 0 < 2 * φ - m := by omega
  have hdiv : (2 * φ - 1) % (2 * φ - m) = 0 := by rw [← hA]; simp
  have hqd : (2 * φ - 1) / (2 * φ - m) = q := by
    rw [← hA]; exact Nat.mul_div_cancel_left q hApos
  unfold oneOk oneOkQ at h
  simp only [r_mul, r_sub, r_mod, r_div] at h
  rw [hqd, hdiv] at h
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.blt_eq,
    Bool.and_eq_true, Bool.not_eq_true', r_beq_false] at h
  have hhd := head_le_of_good NN cs hg q hmem
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at heq
    · exact h0
  have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_left q hm1) hN
  rcases h with ((((h | h) | h) | h) | h)
  · omega
  · omega
  · exact h hcop
  · obtain ⟨h1, h2⟩ := h
    rcases hmem with hm | hm
    · have : cs.contains q = true := List.contains_iff_mem.mpr hm
      rw [this] at h2; exact absurd h2 (by simp)
    · omega
  · apply h
    rw [pmw_eq 16 2 (q - 1) q (by omega)]
    exact fermat2 hq h5

def invR (A : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s0, _ => s0
  | f + 1, r0, r1, s0, s1 =>
    bif Nat.beq r1 0 then s0 else
      invR A f r1 (Nat.mod r0 r1) s1
        (Nat.mod (Nat.add s0 (Nat.sub A (Nat.mod (Nat.mul (Nat.div r0 r1) s1) A))) A)

/-- a candidate inverse of `m` modulo `M` (only used after checking `m * r ≡ 1`) -/
def inv (m M : ℕ) : ℕ := Nat.mod (invR M 1000 M (Nat.mod m M) 0 1) M

/-- admissible sets `T` for prefix `m` and candidate list `cs` -/
def Adm (NN : ℕ) (cs : List ℕ) (m : ℕ) (T : Finset ℕ) : Prop :=
  (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p ∈ cs ∨ NN ≤ p)) ∧ (∀ p ∈ T, Nat.Coprime m (p - 1)) ∧
    (∀ p ∈ T, ∀ q ∈ T, ¬ p ∣ q - 1) ∧ (∀ p ∈ T, Nat.Coprime m p)

/-- `n = m ∏ T ≤ N` is a solution of `n = 2 φ ∏ (p - 1) + 1` passing the base-2 Fermat test -/
def Sol (N m φ n : ℕ) (T : Finset ℕ) : Prop :=
  m * ∏ p ∈ T, p = n ∧ n ≤ N ∧ n = 2 * φ * (∏ p ∈ T, (p - 1)) + 1 ∧ 2 ^ (n - 1) % n = 1

def NoSol (N NN : ℕ) (cs : List ℕ) (m φ k : ℕ) : Prop :=
  ∀ n T, Adm NN cs m T → k ≤ T.card → Sol N m φ n T → False

def leafB (N m M r : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.mul m r) M) 1 && lr N m M (Nat.add (Nat.div (Nat.div N m) M) 2) r

def nodeChk (N J NN : ℕ) (cs : List ℕ) (m φ : ℕ) (rec : Bool) : Bool :=
  bif Nat.ble (Nat.mul 2 φ) m then true else
  bif Nat.ble (Nat.add (Nat.div (Nat.div N m) (Nat.mul 2 φ)) 1) J then
    leafB N m (Nat.mul 2 φ) (inv m (Nat.mul 2 φ))
  else (oneOk N NN cs m φ && rec)

def hitC (cache : List (ℕ × ℕ × ℕ)) (p m φ : ℕ) : Bool :=
  cache.any (fun e => Nat.beq e.1 p && Nat.beq e.2.1 m && Nat.beq e.2.2 φ)

def bl (N J NN : ℕ) (cache : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], m, φ, k => Nat.beq (prK2 N m φ NN 200 k) 0
  | p :: cs, m, φ, k =>
    Nat.beq (prK2 N m φ p 200 k) 0 ||
      ((!(Nat.beq (Nat.gcd m (Nat.sub p 1)) 1) ||
          hitC cache p (Nat.mul m p) (Nat.mul φ (Nat.sub p 1)) ||
          nodeChk N J NN cs (Nat.mul m p) (Nat.mul φ (Nat.sub p 1))
            (bl N J NN cache cs (Nat.mul m p) (Nat.mul φ (Nat.sub p 1)) 2)) &&
        bl N J NN cache cs m φ (prK2 N m φ p 200 k))

/-- a verified sub-search: no admissible `T` of primes `> p` (from `PL` or `≥ NN`) completes `(m, φ)` -/
def NoSolP (N NN p m φ : ℕ) : Prop :=
  ∀ n T, (∀ q ∈ T, q.Prime ∧ 5 ≤ q ∧ p < q ∧ (q ∈ PL ∨ NN ≤ q)) → (∀ q ∈ T, Nat.Coprime m (q - 1)) →
    (∀ a ∈ T, ∀ b ∈ T, ¬ a ∣ b - 1) → (∀ q ∈ T, Nat.Coprime m q) → 1 ≤ T.card → Sol N m φ n T → False

theorem nodeChk_sound (N J NN : ℕ) (hN128 : N < 2 ^ 128) (cs : List ℕ) (hg : good NN cs) (m φ : ℕ)
    (hm : 0 < m) (hφ : 0 < φ) (rec : Bool) (hrec : rec = true → NoSol N NN cs m φ 2)
    (h : nodeChk N J NN cs m φ rec = true) : NoSol N NN cs m φ 1 := by
  intro n T hA hcard hS
  obtain ⟨hT, hcop, hadm, hcm⟩ := hA
  obtain ⟨hmn, hnN, heq, hf⟩ := hS
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hx5 : 5 ≤ ∏ p ∈ T, p := by
    have := pow_card_le 5 T (fun p hp => (hT p hp).2.1)
    have : 5 ^ 1 ≤ 5 ^ T.card := Nat.pow_le_pow_right (by norm_num) hcard
    omega
  unfold nodeChk at h
  simp only [Bool.cond_eq_ite, Nat.ble_eq, r_mul, r_add, r_div] at h
  split at h
  · next he =>
    exact early_ok m φ hφ he T (fun p hp => (hT p hp).1) hne (by rw [hmn]; exact heq)
  · next he =>
    have hM2pos : 0 < 2 * φ := by omega
    split at h
    · next hJ =>
      unfold leafB at h
      simp only [Bool.and_eq_true, Nat.beq_eq, r_mul, r_mod, r_add, r_div] at h
      obtain ⟨hinv, h⟩ := h
      set r := inv m (2 * φ) with hr
      have hmx : m * (∏ p ∈ T, p) % (2 * φ) = 1 := by
        rw [hmn, heq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hxr : (∏ p ∈ T, p) % (2 * φ) = r % (2 * φ) := by
        have e1 : (∏ p ∈ T, p) * (m * r) % (2 * φ) = (∏ p ∈ T, p) % (2 * φ) := by
          rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
        have e2 : (∏ p ∈ T, p) * (m * r) % (2 * φ) = r % (2 * φ) := by
          rw [show (∏ p ∈ T, p) * (m * r) = (m * ∏ p ∈ T, p) * r by ring, Nat.mul_mod, hmx,
            Nat.one_mul, Nat.mod_mod]
        rw [← e1, e2]
      have hrlt : r < 2 * φ := by
        rw [hr]; unfold inv; rw [r_mod]; exact Nat.mod_lt _ hM2pos
      have hxN : (∏ p ∈ T, p) ≤ N / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
      have hrx : r ≤ ∏ p ∈ T, p := by
        have := Nat.mod_le (∏ p ∈ T, p) (2 * φ)
        rw [hxr, Nat.mod_eq_of_lt hrlt] at this; exact this
      rcases lr_sound N m (2 * φ) _ _ h (∏ p ∈ T, p) hrx hxN hxr with hl | hl
      · exact hl (Nat.Coprime.prod_right (fun p hp => hcm p hp))
      apply hl
      rw [pmw_eq 16 2 (m * (∏ p ∈ T, p) - 1) (∏ p ∈ T, p) (by norm_num; omega), hmn]
      have hdvd : (∏ p ∈ T, p) ∣ n := ⟨m, by rw [← hmn]; ring⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hf]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.eq_or_lt_of_le hcard with hc1 | hc2
      · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc1.symm
        simp only [Finset.prod_singleton] at hmn heq
        have hq := hT q (Finset.mem_singleton_self q)
        exact oneOk_sound N NN hN128 cs hg m φ (by omega) h1 q hq.1 hq.2.1 hq.2.2
          (hcop q (Finset.mem_singleton_self q)) (by omega) (by rw [hmn]; exact heq)
      · exact hrec h2 n T ⟨hT, hcop, hadm, hcm⟩ hc2 ⟨hmn, hnN, heq, hf⟩

theorem bl_sound (N J NN : ℕ) (hN128 : N < 2 ^ 128) (hNN : 2 ≤ NN) (cache : List (ℕ × ℕ × ℕ))
    (hcache : ∀ e ∈ cache, NoSolP N NN e.1 e.2.1 e.2.2) : ∀ (cs : List ℕ) (m φ k : ℕ),
    good NN cs → (∀ q ∈ cs, q ∈ PL) → 0 < m → 0 < φ → 1 ≤ k → InvK m φ (cs.headD NN) k →
    bl N J NN cache cs m φ k = true → NoSol N NN cs m φ 2 := by
  intro cs
  induction cs with
  | nil =>
    intro m φ k _ _ _ _ hk hinv h n T hA hcard hS
    obtain ⟨hT, _, _, _⟩ := hA
    obtain ⟨hmn, hnN, heq, _⟩ := hS
    simp only [bl, Nat.beq_eq] at h
    exact prK2_excl N m φ NN k hNN hk hinv h T (fun q hq => ⟨(hT q hq).1, by
      rcases (hT q hq).2.2 with h' | h'
      · simp at h'
      · exact h'⟩) hcard (by omega) (by omega)
  | cons p cs ih =>
    intro m φ k hg hsub hm hφ hk hinv h n T hA hcard hS
    have hsub' : ∀ q ∈ cs, q ∈ PL := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp2, hpN, hpcs, hgcs⟩ := hg
    obtain ⟨hT, hcop, hadm, hcm⟩ := hA
    have hS' := hS
    obtain ⟨hmn, hnN, heq, hf⟩ := hS
    have hge : ∀ q ∈ T, p ≤ q := by
      intro q hq
      rcases (hT q hq).2.2 with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact le_rfl
        · exact (hpcs q h'').le
      · omega
    simp only [List.headD_cons] at hinv
    unfold bl at h
    simp only [r_mul, r_sub] at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Nat.beq_eq] at h
      exact prK2_excl N m φ p k hp2 hk hinv h T (fun q hq => ⟨(hT q hq).1, hge q hq⟩) hcard
        (by omega) (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', r_beq_false,
      ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hpT : p ∈ T
    · have hpp := (hT p hpT).1
      have hgp : Nat.gcd m (p - 1) = 1 := hcop p hpT
      have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
      have this : NoSol N NN cs (m * p) (φ * (p - 1)) 1 := by
        rcases h1 with (h1 | h1) | h1
        · exact absurd hgp h1
        · -- cache hit
          obtain ⟨e, he, hee⟩ := List.any_eq_true.mp h1
          simp only [Bool.and_eq_true, Nat.beq_eq] at hee
          obtain ⟨⟨e1, e2⟩, e3⟩ := hee
          have hE := hcache e he
          rw [e1, e2, e3] at hE
          intro n' T' hA' hc' hS'
          obtain ⟨hT', hcop', hadm', hcm'⟩ := hA'
          exact hE n' T' (fun q hq => ⟨(hT' q hq).1, (hT' q hq).2.1, by
              rcases (hT' q hq).2.2 with h' | h'
              · exact hpcs q h'
              · omega, by
              rcases (hT' q hq).2.2 with h' | h'
              · exact Or.inl (hsub' q h')
              · exact Or.inr h'⟩) hcop' hadm' hcm' hc' hS'
        · exact nodeChk_sound N J NN hN128 cs hgcs (m * p) (φ * (p - 1)) (Nat.mul_pos hm (by omega))
            (Nat.mul_pos hφ hp1) _ (fun hb => ih (m * p) (φ * (p - 1)) 2 hgcs hsub' (Nat.mul_pos hm (by omega))
              (Nat.mul_pos hφ hp1) (by norm_num) (fun K h2 hK => by omega) hb) h1
      apply this n (T.erase p)
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq
          obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
          refine ⟨(hT q hqT).1, (hT q hqT).2.1, ?_⟩
          rcases (hT q hqT).2.2 with h' | h'
          · rcases List.mem_cons.mp h' with h'' | h''
            · exact absurd h'' hne
            · exact Or.inl h''
          · exact Or.inr h'
        · intro q hq
          obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
          exact Nat.Coprime.mul_left (hcop q hqT)
            ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (hadm p hpT q hqT))
        · intro a ha b hb
          exact hadm a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
        · intro q hq
          obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
          exact Nat.Coprime.mul_left (hcm q hqT) ((Nat.coprime_primes hpp (hT q hqT).1).mpr (Ne.symm hne))
      · rw [Finset.card_erase_of_mem hpT]; omega
      · refine ⟨?_, hnN, ?_, hf⟩
        · rw [← hmn, ← Finset.mul_prod_erase T (fun q => q) hpT]; ring
        · rw [heq, ← Finset.mul_prod_erase T (fun q => q - 1) hpT]; ring
    · have hk0 : prK2 N m φ p 200 k ≠ 0 := by
        intro h0
        exact prK2_excl N m φ p k hp2 hk hinv h0 T (fun q hq => ⟨(hT q hq).1, hge q hq⟩) hcard
          (by omega) (by omega)
      have hinv2 := (prK2_sound N m φ p (by omega) 200 k hk hinv).2
      have hhead : p ≤ cs.headD NN := by
        cases cs with
        | nil => simp only [List.headD_nil]; omega
        | cons a t => simp only [List.headD_cons]; exact (hpcs a List.mem_cons_self).le
      exact ih m φ _ hgcs hsub' hm hφ (by omega) (invK_mono (by omega) hhead hinv2) h2 n T
        ⟨fun q hq => ⟨(hT q hq).1, (hT q hq).2.1, by
        rcases (hT q hq).2.2 with h' | h'
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact absurd hq hpT
          · exact Or.inl h''
        · exact Or.inr h'⟩, hcop, hadm, hcm⟩ hcard hS'

theorem good_dropWhile (N : ℕ) (P : ℕ → Bool) : ∀ l : List ℕ, good N l → good N (l.dropWhile P) := by
  intro l
  induction l with
  | nil => intro h; exact h
  | cons a l ih =>
    intro h
    rw [List.dropWhile_cons]
    split
    · exact ih h.2.2.2
    · exact h

theorem mem_dropWhile_of_good (N c : ℕ) : ∀ l : List ℕ, good N l → ∀ p ∈ l, c ≤ p →
    p ∈ l.dropWhile (fun x => decide (x < c)) := by
  intro l
  induction l with
  | nil => intro _ p hp; simp at hp
  | cons a l ih =>
    intro h p hp hc
    rw [List.dropWhile_cons]
    split
    · next ha =>
      have ha' : a < c := by simpa using ha
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · exact ih h.2.2.2 p hp' hc
    · exact hp

theorem noSolP_of_chunk (N J NN : ℕ) (hN128 : N < 2 ^ 128) (hNN : 2 ≤ NN) (hPL : good NN PL)
    (p m φ : ℕ) (hm : 0 < m) (hφ : 0 < φ)
    (h : nodeChk N J NN (PL.dropWhile (fun x => decide (x < p + 1))) m φ
      (bl N J NN [] (PL.dropWhile (fun x => decide (x < p + 1))) m φ 2) = true) :
    NoSolP N NN p m φ := by
  have hg := good_dropWhile NN (fun x => decide (x < p + 1)) PL hPL
  have hsub : ∀ q ∈ PL.dropWhile (fun x => decide (x < p + 1)), q ∈ PL :=
    fun q hq => (List.dropWhile_sublist _).subset hq
  have := nodeChk_sound N J NN hN128 _ hg m φ hm hφ _
    (fun hb => bl_sound N J NN hN128 hNN [] (by simp) _ m φ 2 hg hsub hm hφ (by norm_num)
      (fun K h2 hK => by omega) hb) h
  intro n T hT hcop hadm hcm hc hS
  exact this n T ⟨fun q hq => ⟨(hT q hq).1, (hT q hq).2.1, by
      rcases (hT q hq).2.2.2 with h' | h'
      · exact Or.inl (mem_dropWhile_of_good NN (p + 1) PL hPL q h' (by have := (hT q hq).2.2.1; omega))
      · exact Or.inr h'⟩, hcop, hadm, hcm⟩ hc hS

theorem noSolP_of_chunkC (N J NN : ℕ) (hN128 : N < 2 ^ 128) (hNN : 2 ≤ NN) (hPL : good NN PL)
    (cache : List (ℕ × ℕ × ℕ)) (hcache : ∀ e ∈ cache, NoSolP N NN e.1 e.2.1 e.2.2)
    (p m φ : ℕ) (hm : 0 < m) (hφ : 0 < φ)
    (h : nodeChk N J NN (PL.dropWhile (fun x => decide (x < p + 1))) m φ
      (bl N J NN cache (PL.dropWhile (fun x => decide (x < p + 1))) m φ 2) = true) :
    NoSolP N NN p m φ := by
  have hg := good_dropWhile NN (fun x => decide (x < p + 1)) PL hPL
  have hsub : ∀ q ∈ PL.dropWhile (fun x => decide (x < p + 1)), q ∈ PL :=
    fun q hq => (List.dropWhile_sublist _).subset hq
  have := nodeChk_sound N J NN hN128 _ hg m φ hm hφ _
    (fun hb => bl_sound N J NN hN128 hNN cache hcache _ m φ 2 hg hsub hm hφ (by norm_num)
      (fun K h2 hK => by omega) hb) h
  intro n T hT hcop hadm hcm hc hS
  exact this n T ⟨fun q hq => ⟨(hT q hq).1, (hT q hq).2.1, by
      rcases (hT q hq).2.2.2 with h' | h'
      · exact Or.inl (mem_dropWhile_of_good NN (p + 1) PL hPL q h' (by have := (hT q hq).2.2.1; omega))
      · exact Or.inr h'⟩, hcop, hadm, hcm⟩ hc hS

set_option maxRecDepth 100000 in
def coverC0 : cover 10000 5 (PL.dropWhile (fun x => decide (x < 5))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def coverC1 : cover 9995 10005 (PL.dropWhile (fun x => decide (x < 10005))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def basicFacts :
    (okB NN PL = true) ∧ (okB NN (3 :: PL) = true) ∧
    (achk 3 NN PL 1 1 40 = true) ∧ (achk 4 NN (3 :: PL) 1 1 60 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem PL_complete {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hN : p < NN) : p ∈ PL := by
  unfold NN at hN
  have hmem : ∀ c f, cover f c (PL.dropWhile (fun x => decide (x < c))) = true → c ≤ p → p < c + f →
      p ∈ PL := fun c f h h1 h2 =>
    (List.dropWhile_sublist _).subset (cover_sound f c _ h p hp h1 h2)
  rcases Nat.lt_or_ge p 10005 with h0 | h0
  · exact hmem 5 10000 coverC0 (by omega) (by omega)
  exact hmem 10005 9995 coverC1 (by omega) (by omega)

theorem good_PL : good NN PL := good_of_okB NN PL basicFacts.1

theorem good_PL3 : good NN (3 :: PL) := good_of_okB NN (3 :: PL) basicFacts.2.1

theorem achk_three : achk 3 NN PL 1 1 40 = true := basicFacts.2.2.1

theorem achk_four : achk 4 NN (3 :: PL) 1 1 60 = true := basicFacts.2.2.2

theorem N_lt : 10 ^ 34 < 2 ^ 128 := by norm_num

set_option maxRecDepth 100000 in
def chunk0 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 538664495005 274328322048 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 538664495005 274328322048 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 21212487205 11263131648 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 21212487205 11263131648 2) = true) := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

theorem ns_0 : NoSolP (10 ^ 34) NN 73 538664495005 274328322048 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 538664495005 274328322048 (by norm_num) (by norm_num) chunk0.1

theorem ns_1 : NoSolP (10 ^ 34) NN 83 21212487205 11263131648 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 21212487205 11263131648 (by norm_num) (by norm_num) chunk0.2

set_option maxRecDepth 100000 in
def chunk1 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 13361910835 6985211904 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 67 + 1))) 13361910835 6985211904 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 107 + 1))) 976900016365 501358657536 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 107 + 1))) 976900016365 501358657536 2) = true) := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

theorem ns_2 : NoSolP (10 ^ 34) NN 67 13361910835 6985211904 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 67 13361910835 6985211904 (by norm_num) (by norm_num) chunk1.1

theorem ns_3 : NoSolP (10 ^ 34) NN 107 976900016365 501358657536 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 107 976900016365 501358657536 (by norm_num) (by norm_num) chunk1.2

set_option maxRecDepth 100000 in
def chunk2 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 59 + 1))) 15078755965 7966605312 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 59 + 1))) 15078755965 7966605312 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 885600949415 454060670976 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 885600949415 454060670976 2) = true) := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

theorem ns_4 : NoSolP (10 ^ 34) NN 59 15078755965 7966605312 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 59 15078755965 7966605312 (by norm_num) (by norm_num) chunk2.1

theorem ns_5 : NoSolP (10 ^ 34) NN 97 885600949415 454060670976 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 885600949415 454060670976 (by norm_num) (by norm_num) chunk2.2

set_option maxRecDepth 100000 in
def chunk3 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 226473065 120434688 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 67 + 1))) 226473065 120434688 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 812561695855 416222281728 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 812561695855 416222281728 2) = true) := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

theorem ns_6 : NoSolP (10 ^ 34) NN 67 226473065 120434688 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 67 226473065 120434688 (by norm_num) (by norm_num) chunk3.1

theorem ns_7 : NoSolP (10 ^ 34) NN 89 812561695855 416222281728 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 812561695855 416222281728 (by norm_num) (by norm_num) chunk3.2

set_option maxRecDepth 100000 in
def chunk4 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 611703748565 312166711296 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 611703748565 312166711296 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 11130982135 5780865024 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 11130982135 5780865024 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 173 + 1))) 1449654089065 745731588096 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 173 + 1))) 1449654089065 745731588096 2) = true) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_8 : NoSolP (10 ^ 34) NN 73 611703748565 312166711296 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 611703748565 312166711296 (by norm_num) (by norm_num) chunk4.1

theorem ns_9 : NoSolP (10 ^ 34) NN 89 11130982135 5780865024 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 11130982135 5780865024 (by norm_num) (by norm_num) chunk4.2.1

theorem ns_10 : NoSolP (10 ^ 34) NN 173 1449654089065 745731588096 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 173 1449654089065 745731588096 (by norm_num) (by norm_num) chunk4.2.2

set_option maxRecDepth 100000 in
def chunk5 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 17 + 1))) 595 384 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 17 + 1))) 595 384 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 59 + 1))) 320824595 173187072 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 59 + 1))) 320824595 173187072 2) = true) := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

theorem ns_11 : NoSolP (10 ^ 34) NN 17 595 384 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 17 595 384 (by norm_num) (by norm_num) chunk5.1

theorem ns_12 : NoSolP (10 ^ 34) NN 59 320824595 173187072 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 59 320824595 173187072 (by norm_num) (by norm_num) chunk5.2

set_option maxRecDepth 100000 in
def chunk6 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 19 + 1))) 8645 5184 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 19 + 1))) 8645 5184 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 17123333045 9065447424 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 67 + 1))) 17123333045 9065447424 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 47 + 1))) 363545 211968 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 47 + 1))) 363545 211968 2) = true) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_13 : NoSolP (10 ^ 34) NN 19 8645 5184 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 19 8645 5184 (by norm_num) (by norm_num) chunk6.1

theorem ns_14 : NoSolP (10 ^ 34) NN 67 17123333045 9065447424 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 67 17123333045 9065447424 (by norm_num) (by norm_num) chunk6.2.1

theorem ns_15 : NoSolP (10 ^ 34) NN 47 363545 211968 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 47 363545 211968 (by norm_num) (by norm_num) chunk6.2.2

set_option maxRecDepth 100000 in
def chunk7 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 612454151855 312429477888 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 612454151855 312429477888 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 757782255685 387843489792 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 757782255685 387843489792 2) = true) := by
  refine ⟨?_, ?_⟩
  all_goals decide +kernel

theorem ns_16 : NoSolP (10 ^ 34) NN 83 612454151855 312429477888 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 612454151855 312429477888 (by norm_num) (by norm_num) chunk7.1

theorem ns_17 : NoSolP (10 ^ 34) NN 83 757782255685 387843489792 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 757782255685 387843489792 (by norm_num) (by norm_num) chunk7.2

set_option maxRecDepth 100000 in
def chunk8 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 14558499865 7620231168 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 14558499865 7620231168 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 695498782615 355523198976 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 695498782615 355523198976 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 227 + 1))) 112226689103165 56831684050944 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 227 + 1))) 112226689103165 56831684050944 2) = true) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_18 : NoSolP (10 ^ 34) NN 73 14558499865 7620231168 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 14558499865 7620231168 (by norm_num) (by norm_num) chunk8.1

theorem ns_19 : NoSolP (10 ^ 34) NN 83 695498782615 355523198976 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 695498782615 355523198976 (by norm_num) (by norm_num) chunk8.2.1

theorem ns_20 : NoSolP (10 ^ 34) NN 227 112226689103165 56831684050944 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 227 112226689103165 56831684050944 (by norm_num) (by norm_num) chunk8.2.2

set_option maxRecDepth 100000 in
def chunk9 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 10380578845 5386715136 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 10380578845 5386715136 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 656727945965 335290171392 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 656727945965 335290171392 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 280556185 149630976 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 280556185 149630976 2) = true) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_21 : NoSolP (10 ^ 34) NN 83 10380578845 5386715136 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 10380578845 5386715136 (by norm_num) (by norm_num) chunk9.1

theorem ns_22 : NoSolP (10 ^ 34) NN 89 656727945965 335290171392 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 656727945965 335290171392 (by norm_num) (by norm_num) chunk9.2.1

theorem ns_23 : NoSolP (10 ^ 34) NN 83 280556185 149630976 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 280556185 149630976 (by norm_num) (by norm_num) chunk9.2.2

set_option maxRecDepth 100000 in
def chunk10 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 7 + 1))) 7 6 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 7 + 1))) 7 6 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 47 + 1))) 6907355 3815424 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 47 + 1))) 6907355 3815424 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 16552814915 8678596608 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 16552814915 8678596608 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 396952465 214990848 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 396952465 214990848 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_24 : NoSolP (10 ^ 34) NN 7 7 6 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 7 7 6 (by norm_num) (by norm_num) chunk10.1

theorem ns_25 : NoSolP (10 ^ 34) NN 47 6907355 3815424 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 47 6907355 3815424 (by norm_num) (by norm_num) chunk10.2.1

theorem ns_26 : NoSolP (10 ^ 34) NN 83 16552814915 8678596608 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 16552814915 8678596608 (by norm_num) (by norm_num) chunk10.2.2.1

theorem ns_27 : NoSolP (10 ^ 34) NN 73 396952465 214990848 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 396952465 214990848 (by norm_num) (by norm_num) chunk10.2.2.2

set_option maxRecDepth 100000 in
def chunk11 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 246754235 131383296 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 246754235 131383296 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 745775803045 381537091584 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 745775803045 381537091584 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 23 + 1))) 177905 101376 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 23 + 1))) 177905 101376 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 109 + 1))) 995159829755 510818254848 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 109 + 1))) 995159829755 510818254848 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_28 : NoSolP (10 ^ 34) NN 73 246754235 131383296 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 246754235 131383296 (by norm_num) (by norm_num) chunk11.1

theorem ns_29 : NoSolP (10 ^ 34) NN 89 745775803045 381537091584 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 745775803045 381537091584 (by norm_num) (by norm_num) chunk11.2.1

theorem ns_30 : NoSolP (10 ^ 34) NN 23 177905 101376 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 23 177905 101376 (by norm_num) (by norm_num) chunk11.2.2.1

theorem ns_31 : NoSolP (10 ^ 34) NN 109 995159829755 510818254848 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 109 995159829755 510818254848 (by norm_num) (by norm_num) chunk11.2.2.2

set_option maxRecDepth 100000 in
def chunk12 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 715759671445 365771096064 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 715759671445 365771096064 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 812811830285 416222281728 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 812811830285 416222281728 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 107 + 1))) 789549328295 403872251904 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 107 + 1))) 789549328295 403872251904 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 12131519855 6306398208 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 12131519855 6306398208 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 36090521165335 18105669255168 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 36090521165335 18105669255168 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_32 : NoSolP (10 ^ 34) NN 97 715759671445 365771096064 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 715759671445 365771096064 (by norm_num) (by norm_num) chunk12.1

theorem ns_33 : NoSolP (10 ^ 34) NN 97 812811830285 416222281728 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 812811830285 416222281728 (by norm_num) (by norm_num) chunk12.2.1

theorem ns_34 : NoSolP (10 ^ 34) NN 107 789549328295 403872251904 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 107 789549328295 403872251904 (by norm_num) (by norm_num) chunk12.2.2.1

theorem ns_35 : NoSolP (10 ^ 34) NN 97 12131519855 6306398208 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 12131519855 6306398208 (by norm_num) (by norm_num) chunk12.2.2.2.1

theorem ns_36 : NoSolP (10 ^ 34) NN 73 36090521165335 18105669255168 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 36090521165335 18105669255168 (by norm_num) (by norm_num) chunk12.2.2.2.2

set_option maxRecDepth 100000 in
def chunk13 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 18656765855 9889579008 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 18656765855 9889579008 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 47955897986815 24140892340224 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 47955897986815 24140892340224 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 44000772379655 22129151311872 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 44000772379655 22129151311872 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 41034428174285 20620345540608 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 41034428174285 20620345540608 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 109 + 1))) 804307259665 411492483072 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 109 + 1))) 804307259665 411492483072 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 37 + 1))) 286195 165888 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 37 + 1))) 286195 165888 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 107 + 1))) 52899804995765 26655568625664 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 107 + 1))) 52899804995765 26655568625664 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_37 : NoSolP (10 ^ 34) NN 73 18656765855 9889579008 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 18656765855 9889579008 (by norm_num) (by norm_num) chunk13.1

theorem ns_38 : NoSolP (10 ^ 34) NN 97 47955897986815 24140892340224 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 47955897986815 24140892340224 (by norm_num) (by norm_num) chunk13.2.1

theorem ns_39 : NoSolP (10 ^ 34) NN 89 44000772379655 22129151311872 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 44000772379655 22129151311872 (by norm_num) (by norm_num) chunk13.2.2.1

theorem ns_40 : NoSolP (10 ^ 34) NN 83 41034428174285 20620345540608 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 41034428174285 20620345540608 (by norm_num) (by norm_num) chunk13.2.2.2.1

theorem ns_41 : NoSolP (10 ^ 34) NN 109 804307259665 411492483072 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 109 804307259665 411492483072 (by norm_num) (by norm_num) chunk13.2.2.2.2.1

theorem ns_42 : NoSolP (10 ^ 34) NN 37 286195 165888 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 37 286195 165888 (by norm_num) (by norm_num) chunk13.2.2.2.2.2.1

theorem ns_43 : NoSolP (10 ^ 34) NN 107 52899804995765 26655568625664 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 107 52899804995765 26655568625664 (by norm_num) (by norm_num) chunk13.2.2.2.2.2.2

set_option maxRecDepth 100000 in
def chunk14 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 17749403945 9313615872 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 17749403945 9313615872 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 109 + 1))) 53888586397555 27158503882752 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 109 + 1))) 53888586397555 27158503882752 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 107 + 1))) 896606864335 459578769408 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 107 + 1))) 896606864335 459578769408 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 364326235 197074944 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 67 + 1))) 364326235 197074944 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 107 + 1))) 13382192005 6963314688 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 107 + 1))) 13382192005 6963314688 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 19344855985 10160308224 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 19344855985 10160308224 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 109 + 1))) 913365871145 468250066944 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 109 + 1))) 913365871145 468250066944 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 13 + 1))) 65 48 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 13 + 1))) 65 48 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 59 + 1))) 8670935 4810752 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 59 + 1))) 8670935 4810752 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 163 + 1))) 80585684245885 40737755824128 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 163 + 1))) 80585684245885 40737755824128 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 163 + 1))) 1202771406655 617238724608 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 163 + 1))) 1202771406655 617238724608 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_44 : NoSolP (10 ^ 34) NN 89 17749403945 9313615872 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 17749403945 9313615872 (by norm_num) (by norm_num) chunk14.1

theorem ns_45 : NoSolP (10 ^ 34) NN 109 53888586397555 27158503882752 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 109 53888586397555 27158503882752 (by norm_num) (by norm_num) chunk14.2.1

theorem ns_46 : NoSolP (10 ^ 34) NN 107 896606864335 459578769408 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 107 896606864335 459578769408 (by norm_num) (by norm_num) chunk14.2.2.1

theorem ns_47 : NoSolP (10 ^ 34) NN 67 364326235 197074944 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 67 364326235 197074944 (by norm_num) (by norm_num) chunk14.2.2.2.1

theorem ns_48 : NoSolP (10 ^ 34) NN 107 13382192005 6963314688 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 107 13382192005 6963314688 (by norm_num) (by norm_num) chunk14.2.2.2.2.1

theorem ns_49 : NoSolP (10 ^ 34) NN 97 19344855985 10160308224 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 19344855985 10160308224 (by norm_num) (by norm_num) chunk14.2.2.2.2.2.1

theorem ns_50 : NoSolP (10 ^ 34) NN 109 913365871145 468250066944 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 109 913365871145 468250066944 (by norm_num) (by norm_num) chunk14.2.2.2.2.2.2.1

theorem ns_51 : NoSolP (10 ^ 34) NN 13 65 48 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 13 65 48 (by norm_num) (by norm_num) chunk14.2.2.2.2.2.2.2.1

theorem ns_52 : NoSolP (10 ^ 34) NN 59 8670935 4810752 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 59 8670935 4810752 (by norm_num) (by norm_num) chunk14.2.2.2.2.2.2.2.2.1

theorem ns_53 : NoSolP (10 ^ 34) NN 163 80585684245885 40737755824128 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 163 80585684245885 40737755824128 (by norm_num) (by norm_num) chunk14.2.2.2.2.2.2.2.2.2.1

theorem ns_54 : NoSolP (10 ^ 34) NN 163 1202771406655 617238724608 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 163 1202771406655 617238724608 (by norm_num) (by norm_num) chunk14.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 100000 in
def chunk15 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 109 + 1))) 13632326435 7094697984 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 109 + 1))) 13632326435 7094697984 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 300837355 160579584 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 300837355 160579584 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 11 + 1))) 11 10 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 11 + 1))) 11 10 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 167 + 1))) 82563247049465 41743626338304 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 167 + 1))) 82563247049465 41743626338304 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 107 + 1))) 21339171035 11218673664 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 107 + 1))) 21339171035 11218673664 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 173 + 1))) 85529591254835 43252432109568 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 173 + 1))) 85529591254835 43252432109568 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 167 + 1))) 1232287269395 632479186944 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 167 + 1))) 1232287269395 632479186944 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 179 + 1))) 88495935460205 44761237880832 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 179 + 1))) 88495935460205 44761237880832 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 163 + 1))) 1365859055015 702375100416 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 163 + 1))) 1365859055015 702375100416 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 89 + 1))) 22745920015 12087263232 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 89 + 1))) 22745920015 12087263232 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 17 + 1))) 85 64 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 17 + 1))) 85 64 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 19 + 1))) 665 432 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 19 + 1))) 665 432 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 163 + 1))) 1488174791285 766227382272 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 163 + 1))) 1488174791285 766227382272 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 173 + 1))) 1276561063505 655339880448 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 173 + 1))) 1276561063505 655339880448 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 13 + 1))) 13 12 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 13 + 1))) 13 12 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 9846655 5474304 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 67 + 1))) 9846655 5474304 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 193 + 1))) 95417405272735 48281784680448 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 193 + 1))) 95417405272735 48281784680448 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 167 + 1))) 1399377068635 719717695488 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 167 + 1))) 1399377068635 719717695488 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 199 + 1))) 98383749478105 49790590451712 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 199 + 1))) 98383749478105 49790590451712 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 163 + 1))) 20385956045 10642046976 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 163 + 1))) 20385956045 10642046976 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_55 : NoSolP (10 ^ 34) NN 109 13632326435 7094697984 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 109 13632326435 7094697984 (by norm_num) (by norm_num) chunk15.1

theorem ns_56 : NoSolP (10 ^ 34) NN 89 300837355 160579584 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 300837355 160579584 (by norm_num) (by norm_num) chunk15.2.1

theorem ns_57 : NoSolP (10 ^ 34) NN 11 11 10 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 11 11 10 (by norm_num) (by norm_num) chunk15.2.2.1

theorem ns_58 : NoSolP (10 ^ 34) NN 167 82563247049465 41743626338304 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 167 82563247049465 41743626338304 (by norm_num) (by norm_num) chunk15.2.2.2.1

theorem ns_59 : NoSolP (10 ^ 34) NN 107 21339171035 11218673664 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 107 21339171035 11218673664 (by norm_num) (by norm_num) chunk15.2.2.2.2.1

theorem ns_60 : NoSolP (10 ^ 34) NN 173 85529591254835 43252432109568 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 173 85529591254835 43252432109568 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.1

theorem ns_61 : NoSolP (10 ^ 34) NN 167 1232287269395 632479186944 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 167 1232287269395 632479186944 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.1

theorem ns_62 : NoSolP (10 ^ 34) NN 179 88495935460205 44761237880832 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 179 88495935460205 44761237880832 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.1

theorem ns_63 : NoSolP (10 ^ 34) NN 163 1365859055015 702375100416 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 163 1365859055015 702375100416 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.1

theorem ns_64 : NoSolP (10 ^ 34) NN 89 22745920015 12087263232 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 89 22745920015 12087263232 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.1

theorem ns_65 : NoSolP (10 ^ 34) NN 17 85 64 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 17 85 64 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.1

theorem ns_66 : NoSolP (10 ^ 34) NN 19 665 432 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 19 665 432 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_67 : NoSolP (10 ^ 34) NN 163 1488174791285 766227382272 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 163 1488174791285 766227382272 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_68 : NoSolP (10 ^ 34) NN 173 1276561063505 655339880448 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 173 1276561063505 655339880448 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_69 : NoSolP (10 ^ 34) NN 13 13 12 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 13 13 12 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_70 : NoSolP (10 ^ 34) NN 67 9846655 5474304 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 67 9846655 5474304 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_71 : NoSolP (10 ^ 34) NN 193 95417405272735 48281784680448 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 193 95417405272735 48281784680448 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_72 : NoSolP (10 ^ 34) NN 167 1399377068635 719717695488 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 167 1399377068635 719717695488 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_73 : NoSolP (10 ^ 34) NN 199 98383749478105 49790590451712 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 199 98383749478105 49790590451712 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_74 : NoSolP (10 ^ 34) NN 163 20385956045 10642046976 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 163 20385956045 10642046976 (by norm_num) (by norm_num) chunk15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 100000 in
def chunk16 :
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 109 + 1))) 21738034045 11430346752 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 109 + 1))) 21738034045 11430346752 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 167 + 1))) 1524694418065 785146576896 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 167 + 1))) 1524694418065 785146576896 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 327878915 175177728 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 327878915 175177728 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 179 + 1))) 1320834857615 678200573952 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 179 + 1))) 1320834857615 678200573952 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 173 + 1))) 1579473858235 813525368832 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 173 + 1))) 1579473858235 813525368832 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 233 + 1))) 115193033308535 58340489822208 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 233 + 1))) 115193033308535 58340489822208 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 193 + 1))) 1424140377205 731542192128 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 193 + 1))) 1424140377205 731542192128 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 167 + 1))) 20886224905 10904813568 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 167 + 1))) 20886224905 10904813568 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 23 + 1))) 10465 6336 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 23 + 1))) 10465 6336 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 257 + 1))) 127058410130015 64375712907264 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 257 + 1))) 127058410130015 64375712907264 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 179 + 1))) 1499931109495 771745480704 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 179 + 1))) 1499931109495 771745480704 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 83 + 1))) 451329515 244850688 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 83 + 1))) 451329515 244850688 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 10728445 5971968 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 73 + 1))) 10728445 5971968 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 263 + 1))) 130024754335385 65884518678528 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 263 + 1))) 130024754335385 65884518678528 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 97 + 1))) 24790497095 13186105344 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 97 + 1))) 24790497095 13186105344 2) = true) ∧
    (nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 179 + 1))) 1634253298405 841904160768 (bl (10 ^ 34) 1000 NN [] (PL.dropWhile (fun x => decide (x < 179 + 1))) 1634253298405 841904160768 2) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem ns_75 : NoSolP (10 ^ 34) NN 109 21738034045 11430346752 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 109 21738034045 11430346752 (by norm_num) (by norm_num) chunk16.1

theorem ns_76 : NoSolP (10 ^ 34) NN 167 1524694418065 785146576896 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 167 1524694418065 785146576896 (by norm_num) (by norm_num) chunk16.2.1

theorem ns_77 : NoSolP (10 ^ 34) NN 97 327878915 175177728 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 327878915 175177728 (by norm_num) (by norm_num) chunk16.2.2.1

theorem ns_78 : NoSolP (10 ^ 34) NN 179 1320834857615 678200573952 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 179 1320834857615 678200573952 (by norm_num) (by norm_num) chunk16.2.2.2.1

theorem ns_79 : NoSolP (10 ^ 34) NN 173 1579473858235 813525368832 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 173 1579473858235 813525368832 (by norm_num) (by norm_num) chunk16.2.2.2.2.1

theorem ns_80 : NoSolP (10 ^ 34) NN 233 115193033308535 58340489822208 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 233 115193033308535 58340489822208 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.1

theorem ns_81 : NoSolP (10 ^ 34) NN 193 1424140377205 731542192128 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 193 1424140377205 731542192128 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.1

theorem ns_82 : NoSolP (10 ^ 34) NN 167 20886224905 10904813568 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 167 20886224905 10904813568 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.1

theorem ns_83 : NoSolP (10 ^ 34) NN 23 10465 6336 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 23 10465 6336 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.1

theorem ns_84 : NoSolP (10 ^ 34) NN 257 127058410130015 64375712907264 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 257 127058410130015 64375712907264 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.1

theorem ns_85 : NoSolP (10 ^ 34) NN 179 1499931109495 771745480704 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 179 1499931109495 771745480704 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.2.1

theorem ns_86 : NoSolP (10 ^ 34) NN 83 451329515 244850688 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 83 451329515 244850688 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_87 : NoSolP (10 ^ 34) NN 73 10728445 5971968 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 73 10728445 5971968 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_88 : NoSolP (10 ^ 34) NN 263 130024754335385 65884518678528 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 263 130024754335385 65884518678528 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_89 : NoSolP (10 ^ 34) NN 97 24790497095 13186105344 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 97 24790497095 13186105344 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ns_90 : NoSolP (10 ^ 34) NN 179 1634253298405 841904160768 :=
  noSolP_of_chunk _ 1000 NN N_lt NN_two good_PL 179 1634253298405 841904160768 (by norm_num) (by norm_num) chunk16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def cacheC91 : List (ℕ × ℕ × ℕ) := [(73, 36090521165335, 18105669255168), (83, 41034428174285, 20620345540608), (89, 44000772379655, 22129151311872), (97, 47955897986815, 24140892340224), (107, 52899804995765, 26655568625664), (109, 53888586397555, 27158503882752), (163, 80585684245885, 40737755824128), (167, 82563247049465, 41743626338304), (173, 85529591254835, 43252432109568), (179, 88495935460205, 44761237880832), (193, 95417405272735, 48281784680448), (199, 98383749478105, 49790590451712), (227, 112226689103165, 56831684050944), (233, 115193033308535, 58340489822208), (257, 127058410130015, 64375712907264), (263, 130024754335385, 65884518678528)]

theorem hcacheC91 : ∀ e ∈ cacheC91, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC91, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_36
  · exact ns_40
  · exact ns_39
  · exact ns_38
  · exact ns_43
  · exact ns_45
  · exact ns_53
  · exact ns_58
  · exact ns_60
  · exact ns_62
  · exact ns_71
  · exact ns_73
  · exact ns_20
  · exact ns_80
  · exact ns_84
  · exact ns_88

set_option maxRecDepth 100000 in
def comp91 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 494390700895 251467628544 (bl (10 ^ 34) 1000 NN cacheC91 (PL.dropWhile (fun x => decide (x < 67 + 1))) 494390700895 251467628544 2) = true := by
  decide +kernel

theorem ns_91 : NoSolP (10 ^ 34) NN 67 494390700895 251467628544 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC91 hcacheC91 67 494390700895 251467628544 (by norm_num) (by norm_num) comp91

def cacheC92 : List (ℕ × ℕ × ℕ) := [(67, 494390700895, 251467628544), (73, 538664495005, 274328322048), (83, 612454151855, 312429477888), (89, 656727945965, 335290171392), (97, 715759671445, 365771096064), (107, 789549328295, 403872251904), (109, 804307259665, 411492483072), (163, 1202771406655, 617238724608), (167, 1232287269395, 632479186944), (173, 1276561063505, 655339880448), (179, 1320834857615, 678200573952), (193, 1424140377205, 731542192128)]

theorem hcacheC92 : ∀ e ∈ cacheC92, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC92, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_91
  · exact ns_0
  · exact ns_16
  · exact ns_22
  · exact ns_32
  · exact ns_34
  · exact ns_41
  · exact ns_54
  · exact ns_61
  · exact ns_68
  · exact ns_78
  · exact ns_81

set_option maxRecDepth 100000 in
def comp92 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 59 + 1))) 7378965685 3810115584 (bl (10 ^ 34) 1000 NN cacheC92 (PL.dropWhile (fun x => decide (x < 59 + 1))) 7378965685 3810115584 2) = true := by
  decide +kernel

theorem ns_92 : NoSolP (10 ^ 34) NN 59 7378965685 3810115584 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC92 hcacheC92 59 7378965685 3810115584 (by norm_num) (by norm_num) comp92

def cacheC93 : List (ℕ × ℕ × ℕ) := [(73, 611703748565, 312166711296), (83, 695498782615, 355523198976), (89, 745775803045, 381537091584), (97, 812811830285, 416222281728), (107, 896606864335, 459578769408), (109, 913365871145, 468250066944), (163, 1365859055015, 702375100416), (167, 1399377068635, 719717695488), (173, 1449654089065, 745731588096), (179, 1499931109495, 771745480704)]

theorem hcacheC93 : ∀ e ∈ cacheC93, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC93, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_8
  · exact ns_19
  · exact ns_29
  · exact ns_33
  · exact ns_46
  · exact ns_50
  · exact ns_63
  · exact ns_72
  · exact ns_10
  · exact ns_85

set_option maxRecDepth 100000 in
def comp93 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 67 + 1))) 8379503405 4335648768 (bl (10 ^ 34) 1000 NN cacheC93 (PL.dropWhile (fun x => decide (x < 67 + 1))) 8379503405 4335648768 2) = true := by
  decide +kernel

theorem ns_93 : NoSolP (10 ^ 34) NN 67 8379503405 4335648768 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC93 hcacheC93 67 8379503405 4335648768 (by norm_num) (by norm_num) comp93

def cacheC94 : List (ℕ × ℕ × ℕ) := [(83, 757782255685, 387843489792), (89, 812561695855, 416222281728), (97, 885600949415, 454060670976), (107, 976900016365, 501358657536), (109, 995159829755, 510818254848), (163, 1488174791285, 766227382272), (167, 1524694418065, 785146576896), (173, 1579473858235, 813525368832), (179, 1634253298405, 841904160768)]

theorem hcacheC94 : ∀ e ∈ cacheC94, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC94, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_17
  · exact ns_7
  · exact ns_5
  · exact ns_3
  · exact ns_31
  · exact ns_67
  · exact ns_76
  · exact ns_79
  · exact ns_90

set_option maxRecDepth 100000 in
def comp94 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 73 + 1))) 9129906695 4729798656 (bl (10 ^ 34) 1000 NN cacheC94 (PL.dropWhile (fun x => decide (x < 73 + 1))) 9129906695 4729798656 2) = true := by
  decide +kernel

theorem ns_94 : NoSolP (10 ^ 34) NN 73 9129906695 4729798656 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC94 hcacheC94 73 9129906695 4729798656 (by norm_num) (by norm_num) comp94

def cacheC95 : List (ℕ × ℕ × ℕ) := [(59, 7378965685, 3810115584), (67, 8379503405, 4335648768), (73, 9129906695, 4729798656), (83, 10380578845, 5386715136), (89, 11130982135, 5780865024), (97, 12131519855, 6306398208), (107, 13382192005, 6963314688), (109, 13632326435, 7094697984), (163, 20385956045, 10642046976), (167, 20886224905, 10904813568)]

theorem hcacheC95 : ∀ e ∈ cacheC95, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC95, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_92
  · exact ns_93
  · exact ns_94
  · exact ns_21
  · exact ns_9
  · exact ns_35
  · exact ns_48
  · exact ns_55
  · exact ns_74
  · exact ns_82

set_option maxRecDepth 100000 in
def comp95 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 37 + 1))) 125067215 65691648 (bl (10 ^ 34) 1000 NN cacheC95 (PL.dropWhile (fun x => decide (x < 37 + 1))) 125067215 65691648 2) = true := by
  decide +kernel

theorem ns_95 : NoSolP (10 ^ 34) NN 37 125067215 65691648 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC95 hcacheC95 37 125067215 65691648 (by norm_num) (by norm_num) comp95

def cacheC96 : List (ℕ × ℕ × ℕ) := [(67, 13361910835, 6985211904), (73, 14558499865, 7620231168), (83, 16552814915, 8678596608), (89, 17749403945, 9313615872), (97, 19344855985, 10160308224), (107, 21339171035, 11218673664), (109, 21738034045, 11430346752)]

theorem hcacheC96 : ∀ e ∈ cacheC96, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC96, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_2
  · exact ns_18
  · exact ns_26
  · exact ns_44
  · exact ns_49
  · exact ns_59
  · exact ns_75

set_option maxRecDepth 100000 in
def comp96 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 59 + 1))) 199431505 105836544 (bl (10 ^ 34) 1000 NN cacheC96 (PL.dropWhile (fun x => decide (x < 59 + 1))) 199431505 105836544 2) = true := by
  decide +kernel

theorem ns_96 : NoSolP (10 ^ 34) NN 59 199431505 105836544 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC96 hcacheC96 59 199431505 105836544 (by norm_num) (by norm_num) comp96

def cacheC97 : List (ℕ × ℕ × ℕ) := [(37, 125067215, 65691648), (59, 199431505, 105836544), (67, 226473065, 120434688), (73, 246754235, 131383296), (83, 280556185, 149630976), (89, 300837355, 160579584), (97, 327878915, 175177728)]

theorem hcacheC97 : ∀ e ∈ cacheC97, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC97, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_95
  · exact ns_96
  · exact ns_6
  · exact ns_28
  · exact ns_23
  · exact ns_56
  · exact ns_77

set_option maxRecDepth 100000 in
def comp97 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 23 + 1))) 3380195 1824768 (bl (10 ^ 34) 1000 NN cacheC97 (PL.dropWhile (fun x => decide (x < 23 + 1))) 3380195 1824768 2) = true := by
  decide +kernel

theorem ns_97 : NoSolP (10 ^ 34) NN 23 3380195 1824768 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC97 hcacheC97 23 3380195 1824768 (by norm_num) (by norm_num) comp97

def cacheC98 : List (ℕ × ℕ × ℕ) := [(59, 15078755965, 7966605312), (67, 17123333045, 9065447424), (73, 18656765855, 9889579008), (83, 21212487205, 11263131648), (89, 22745920015, 12087263232), (97, 24790497095, 13186105344)]

theorem hcacheC98 : ∀ e ∈ cacheC98, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC98, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_4
  · exact ns_14
  · exact ns_37
  · exact ns_1
  · exact ns_64
  · exact ns_89

set_option maxRecDepth 100000 in
def comp98 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 47 + 1))) 255572135 137355264 (bl (10 ^ 34) 1000 NN cacheC98 (PL.dropWhile (fun x => decide (x < 47 + 1))) 255572135 137355264 2) = true := by
  decide +kernel

theorem ns_98 : NoSolP (10 ^ 34) NN 47 255572135 137355264 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC98 hcacheC98 47 255572135 137355264 (by norm_num) (by norm_num) comp98

def cacheC99 : List (ℕ × ℕ × ℕ) := [(47, 255572135, 137355264), (59, 320824595, 173187072), (67, 364326235, 197074944), (73, 396952465, 214990848), (83, 451329515, 244850688)]

theorem hcacheC99 : ∀ e ∈ cacheC99, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC99, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ns_98
  · exact ns_12
  · exact ns_47
  · exact ns_27
  · exact ns_86

set_option maxRecDepth 100000 in
def comp99 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 37 + 1))) 5437705 2985984 (bl (10 ^ 34) 1000 NN cacheC99 (PL.dropWhile (fun x => decide (x < 37 + 1))) 5437705 2985984 2) = true := by
  decide +kernel

theorem ns_99 : NoSolP (10 ^ 34) NN 37 5437705 2985984 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC99 hcacheC99 37 5437705 2985984 (by norm_num) (by norm_num) comp99

def cacheC100 : List (ℕ × ℕ × ℕ) := [(23, 3380195, 1824768), (37, 5437705, 2985984), (47, 6907355, 3815424), (59, 8670935, 4810752), (67, 9846655, 5474304), (73, 10728445, 5971968)]

theorem hcacheC100 : ∀ e ∈ cacheC100, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC100, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ns_97
  · exact ns_99
  · exact ns_25
  · exact ns_52
  · exact ns_70
  · exact ns_87

set_option maxRecDepth 100000 in
def comp100 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 19 + 1))) 146965 82944 (bl (10 ^ 34) 1000 NN cacheC100 (PL.dropWhile (fun x => decide (x < 19 + 1))) 146965 82944 2) = true := by
  decide +kernel

theorem ns_100 : NoSolP (10 ^ 34) NN 19 146965 82944 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC100 hcacheC100 19 146965 82944 (by norm_num) (by norm_num) comp100

def cacheC101 : List (ℕ × ℕ × ℕ) := [(19, 146965, 82944), (23, 177905, 101376), (37, 286195, 165888), (47, 363545, 211968)]

theorem hcacheC101 : ∀ e ∈ cacheC101, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC101, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ns_100
  · exact ns_30
  · exact ns_42
  · exact ns_15

set_option maxRecDepth 100000 in
def comp101 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 17 + 1))) 7735 4608 (bl (10 ^ 34) 1000 NN cacheC101 (PL.dropWhile (fun x => decide (x < 17 + 1))) 7735 4608 2) = true := by
  decide +kernel

theorem ns_101 : NoSolP (10 ^ 34) NN 17 7735 4608 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC101 hcacheC101 17 7735 4608 (by norm_num) (by norm_num) comp101

def cacheC102 : List (ℕ × ℕ × ℕ) := [(17, 7735, 4608), (19, 8645, 5184), (23, 10465, 6336)]

theorem hcacheC102 : ∀ e ∈ cacheC102, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC102, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ns_101
  · exact ns_13
  · exact ns_83

set_option maxRecDepth 100000 in
def comp102 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 13 + 1))) 455 288 (bl (10 ^ 34) 1000 NN cacheC102 (PL.dropWhile (fun x => decide (x < 13 + 1))) 455 288 2) = true := by
  decide +kernel

theorem ns_102 : NoSolP (10 ^ 34) NN 13 455 288 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC102 hcacheC102 13 455 288 (by norm_num) (by norm_num) comp102

def cacheC103 : List (ℕ × ℕ × ℕ) := [(13, 455, 288), (17, 595, 384), (19, 665, 432)]

theorem hcacheC103 : ∀ e ∈ cacheC103, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC103, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ns_102
  · exact ns_11
  · exact ns_66

set_option maxRecDepth 100000 in
def comp103 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 7 + 1))) 35 24 (bl (10 ^ 34) 1000 NN cacheC103 (PL.dropWhile (fun x => decide (x < 7 + 1))) 35 24 2) = true := by
  decide +kernel

theorem ns_103 : NoSolP (10 ^ 34) NN 7 35 24 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC103 hcacheC103 7 35 24 (by norm_num) (by norm_num) comp103

def cacheC104 : List (ℕ × ℕ × ℕ) := [(7, 35, 24), (13, 65, 48), (17, 85, 64)]

theorem hcacheC104 : ∀ e ∈ cacheC104, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheC104, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ns_103
  · exact ns_51
  · exact ns_65

set_option maxRecDepth 100000 in
def comp104 : nodeChk (10 ^ 34) 1000 NN (PL.dropWhile (fun x => decide (x < 5 + 1))) 5 4 (bl (10 ^ 34) 1000 NN cacheC104 (PL.dropWhile (fun x => decide (x < 5 + 1))) 5 4 2) = true := by
  decide +kernel

theorem ns_104 : NoSolP (10 ^ 34) NN 5 5 4 :=
  noSolP_of_chunkC _ 1000 NN N_lt NN_two good_PL cacheC104 hcacheC104 5 5 4 (by norm_num) (by norm_num) comp104

def cacheL : List (ℕ × ℕ × ℕ) := [(5, 5, 4), (7, 7, 6), (11, 11, 10), (13, 13, 12)]

theorem hcacheL : ∀ e ∈ cacheL, NoSolP (10 ^ 34) NN e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [cacheL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ns_104
  · exact ns_24
  · exact ns_57
  · exact ns_69

set_option maxRecDepth 100000 in
def mainChk : bl (10 ^ 34) 1000 NN cacheL PL 1 1 2 = true := by
  decide +kernel

structure Facts (n : ℕ) : Prop where
  sqf : Squarefree n
  prod_eq : ∏ p ∈ n.primeFactors, p = n
  tot_eq : ∏ p ∈ n.primeFactors, (p - 1) = n.totient
  two_lt : 2 * n.totient < n
  mem3 : ∀ p ∈ n.primeFactors, p.Prime ∧ (p ∈ 3 :: PL ∨ NN ≤ p)
  mem5 : ¬ 3 ∣ n → ∀ p ∈ n.primeFactors, p.Prime ∧ (p ∈ PL ∨ NN ≤ p)
  adm : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q - 1

theorem facts {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : n.totient ∣ n - 1) : Facts n := by
  have hs := squarefree hn.le h
  have hn2 : 2 < n := by
    rcases Nat.lt_or_ge 2 n with h' | h'
    · exact h'
    · exact absurd (by rw [show n = 2 by omega]; exact Nat.prime_two) hc
  have hodd := odd hn2 h
  have hS : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    have : p ≠ 2 := by
      rintro rfl
      exact hodd (Nat.dvd_of_mem_primeFactors hp)
    have := hpp.two_le
    omega
  have h45 : ∀ p, p.Prime → 3 ≤ p → p ≠ 3 → 5 ≤ p := by
    intro p hpp h3 hne
    have h4' : p ≠ 4 := by
      rintro rfl
      exact absurd hpp (by norm_num)
    omega
  refine ⟨hs, Nat.prod_primeFactors_of_squarefree hs, (totient_eq_prod hs).symm,
    two_totient_lt hn hc h, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpp, h3p⟩ := hS p hp
    refine ⟨hpp, ?_⟩
    rcases Nat.lt_or_ge p NN with hlt | hge
    · left
      by_cases h3 : p = 3
      · rw [h3]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (PL_complete hpp (h45 p hpp h3p h3) hlt)
    · exact Or.inr hge
  · intro h3 p hp
    obtain ⟨hpp, h3p⟩ := hS p hp
    refine ⟨hpp, ?_⟩
    have h3' : p ≠ 3 := by
      rintro rfl
      exact h3 (Nat.dvd_of_mem_primeFactors hp)
    rcases Nat.lt_or_ge p NN with hlt | hge
    · exact Or.inl (PL_complete hpp (h45 p hpp h3p h3') hlt)
    · exact Or.inr hge
  · intro p hp q hq
    exact not_dvd_pred hn.le h (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)

/-- If `3 ∣ n` then `n` has at least 61 distinct prime factors. -/
theorem card_of_three_dvd {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : n.totient ∣ n - 1)
    (h3 : 3 ∣ n) : 61 ≤ n.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  have F := facts hn hc h
  have b4 := achk_sound 4 NN NN_two (3 :: PL) 1 1 60 good_PL3 achk_four n.primeFactors F.mem3
    (by omega) (by simp) F.adm
  rw [F.prod_eq, F.tot_eq] at b4
  have := four_totient_lt hn hc h h3
  omega

/-- The multiplier `(n-1)/φ(n)` equals 2 unless `n` has at least 41 distinct prime factors. -/
theorem multiplier_two {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (h : n.totient ∣ n - 1) :
    n = 2 * n.totient + 1 ∨ 41 ≤ n.primeFactors.card := by
  by_cases hcard : 41 ≤ n.primeFactors.card
  · exact Or.inr hcard
  left
  have F := facts hn hc h
  have h3 : ¬ 3 ∣ n := fun h3 => by
    have := card_of_three_dvd hn hc h h3
    omega
  have b3 := achk_sound 3 NN NN_two PL 1 1 40 good_PL achk_three n.primeFactors (F.mem5 h3)
    (by omega) (by simp) F.adm
  rw [F.prod_eq, F.tot_eq] at b3
  have h2 := F.two_lt
  obtain ⟨k, hk⟩ := h
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hk2 : k = 2 := by
    by_contra hne
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k <;> omega
    · have : n.totient * 3 ≤ n.totient * k := Nat.mul_le_mul_left _ hk3
      omega
  subst hk2
  omega



theorem prod_ge (T : Finset ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hT : ∀ p ∈ T, a ≤ p) :
    b ^ (T.card - (b - a)) ≤ ∏ p ∈ T, p := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun p => b ≤ p) (f := fun p => p)
  have hV : (T.filter (fun p => ¬ b ≤ p)).card ≤ b - a := by
    have hsub : T.filter (fun p => ¬ b ≤ p) ⊆ Finset.Ico a b := by
      intro p hp
      obtain ⟨hpT, hpb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ico.mpr ⟨hT p hpT, by omega⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hcard := Finset.card_filter_add_card_filter_not (s := T) (fun p => b ≤ p)
  have hU : b ^ (T.filter (fun p => b ≤ p)).card ≤ ∏ p ∈ T.filter (fun p => b ≤ p), p :=
    pow_card_le b _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hV1 : 1 ≤ ∏ p ∈ T.filter (fun p => ¬ b ≤ p), p := by
    apply Finset.one_le_prod'
    intro p hp; have := hT p (Finset.mem_filter.mp hp).1; omega
  have hle : b ^ (T.card - (b - a)) ≤ b ^ (T.filter (fun p => b ≤ p)).card :=
    Nat.pow_le_pow_right hb (by omega)
  calc b ^ (T.card - (b - a)) ≤ ∏ p ∈ T.filter (fun p => b ≤ p), p := le_trans hle hU
    _ ≤ (∏ p ∈ T.filter (fun p => b ≤ p), p) * ∏ p ∈ T.filter (fun p => ¬ b ≤ p), p :=
        Nat.le_mul_of_pos_right _ hV1
    _ = ∏ p ∈ T, p := hsplit

theorem fermat_n {n : ℕ} (hn : 1 < n) (h : n.totient ∣ n - 1) (hodd : ¬ 2 ∣ n) :
    2 ^ (n - 1) % n = 1 := by
  have hc : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  obtain ⟨k, hk⟩ := h
  have := (Nat.ModEq.pow_totient hc).pow k
  rw [← pow_mul, ← hk, one_pow] at this
  rw [this]
  exact Nat.mod_eq_of_lt hn

theorem bound_of_bl (N J : ℕ) (hN128 : N < 2 ^ 128) (cache : List (ℕ × ℕ × ℕ))
    (hcache : ∀ e ∈ cache, NoSolP N NN e.1 e.2.1 e.2.2) (hb : bl N J NN cache PL 1 1 2 = true) {n : ℕ}
    (hn : 1 < n) (hc : ¬ n.Prime) (h : n.totient ∣ n - 1) (h3 : ¬ 3 ∣ n)
    (heq : n = 2 * n.totient + 1) : N < n := by
  by_contra hle
  push Not at hle
  have F := facts hn hc h
  have hn2 : 2 < n := by
    rcases Nat.lt_or_ge 2 n with h' | h'
    · exact h'
    · exact absurd (by rw [show n = 2 by omega]; exact Nat.prime_two) hc
  have hodd := odd hn2 h
  have hcard : 2 ≤ n.primeFactors.card := by
    by_contra hlt
    push Not at hlt
    rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
    · have : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      have := F.prod_eq
      rw [‹n.primeFactors = ∅›, Finset.prod_empty] at this
      omega
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
      have := F.prod_eq
      rw [hq, Finset.prod_singleton] at this
      have hqp := Nat.prime_of_mem_primeFactors (hq ▸ Finset.mem_singleton_self q)
      exact hc (this ▸ hqp)
  apply bl_sound N J NN hN128 NN_two cache hcache PL 1 1 2 good_PL (fun q hq => hq) (by norm_num)
    (by norm_num) (by norm_num)
    (fun K h2 hK => by omega) hb n n.primeFactors
  · refine ⟨?_, ?_, F.adm, fun p _ => Nat.coprime_one_left _⟩
    · intro p hp
      obtain ⟨hpp, hmem⟩ := F.mem5 h3 p hp
      refine ⟨hpp, ?_, ?_⟩
      · have h2 : p ≠ 2 := fun h2 => hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
        have h3' : p ≠ 3 := fun h3' => h3 (h3' ▸ Nat.dvd_of_mem_primeFactors hp)
        have h4 : p ≠ 4 := fun h4 => by rw [h4] at hpp; exact absurd hpp (by norm_num)
        have := hpp.two_le
        omega
      · exact hmem
    · intro p _; exact Nat.coprime_one_left _
  · exact hcard
  · refine ⟨by rw [one_mul]; exact F.prod_eq, hle, ?_, fermat_n hn h hodd⟩
    rw [mul_one, F.tot_eq]; exact heq


/-- **Kernel-checked**: every composite `n > 1` with `φ(n) ∣ n - 1` exceeds `10^34`. -/
theorem lehmer_gt (n : ℕ) (hn : n > 1) (hc : ¬ Prime n) (h : Nat.totient n ∣ n - 1) :
    10 ^ 34 < n := by
  have hc' : ¬ n.Prime := fun hp => hc (Nat.prime_iff.mp hp)
  have F := facts hn hc' h
  have hn2 : 2 < n := by
    rcases Nat.lt_or_ge 2 n with h' | h'
    · exact h'
    · exact absurd (by rw [show n = 2 by omega]; exact Nat.prime_two) hc'
  have hodd := odd hn2 h
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h2 : p ≠ 2 := fun h2 => hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    have := hpp.two_le
    omega
  by_cases h3 : 3 ∣ n
  · have hcard := card_of_three_dvd hn hc' h h3
    have hb := prod_ge n.primeFactors 3 23 (by norm_num) (by norm_num) hge3
    rw [F.prod_eq] at hb
    have : 23 ^ 41 ≤ 23 ^ (n.primeFactors.card - (23 - 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 10 ^ 34 < 23 ^ 41 := by norm_num
    omega
  · rcases multiplier_two hn hc' h with heq | hcard
    · exact bound_of_bl (10 ^ 34) 1000 N_lt cacheL hcacheL mainChk hn hc' h h3 heq
    · have hge5 : ∀ p ∈ n.primeFactors, 5 ≤ p := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have h3' : p ≠ 3 := fun h3' => h3 (h3' ▸ Nat.dvd_of_mem_primeFactors hp)
        have h4 : p ≠ 4 := fun h4 => by rw [h4] at hpp; exact absurd hpp (by norm_num)
        have := hge3 p hp
        omega
      have hb := prod_ge n.primeFactors 5 13 (by norm_num) (by norm_num) hge5
      rw [F.prod_eq] at hb
      have : 13 ^ 33 ≤ 13 ^ (n.primeFactors.card - (13 - 5)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 10 ^ 34 < 13 ^ 33 := by norm_num
      omega

end Lehmer
