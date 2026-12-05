import FormalConjectures.Wikipedia.LehmerTotient
import Mathlib

/-!
# Lehmer's totient problem: every Lehmer number exceeds `10^30` (kernel-checked)

`Lehmer.lehmer_gt` : for `n > 1`, not prime, with `φ(n) ∣ n - 1`, `10^30 < n`.
Method: size-bounded search over admissible prime prefixes `m` (index 2, primes `≥ 5`), where the
cofactor `R = n / m` is pinned by `m R ≡ 1 (mod 2 φ(m))`, `R ≤ N / m`; few-candidate prefixes become
leaves, each candidate excluded by `2 ^ (n - 1) ≢ 1 (mod R)` (verified binary modpow).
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
def smalls : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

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
def NN : ℕ := 2000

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
  1999]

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

def bl (N J NN : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], m, φ, k => Nat.beq (prK2 N m φ NN 200 k) 0
  | p :: cs, m, φ, k =>
    Nat.beq (prK2 N m φ p 200 k) 0 ||
      ((!(Nat.beq (Nat.gcd m (Nat.sub p 1)) 1) ||
          nodeChk N J NN cs (Nat.mul m p) (Nat.mul φ (Nat.sub p 1))
            (bl N J NN cs (Nat.mul m p) (Nat.mul φ (Nat.sub p 1)) 2)) &&
        bl N J NN cs m φ (prK2 N m φ p 200 k))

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

theorem bl_sound (N J NN : ℕ) (hN128 : N < 2 ^ 128) (hNN : 2 ≤ NN) : ∀ (cs : List ℕ) (m φ k : ℕ),
    good NN cs → 0 < m → 0 < φ → 1 ≤ k → InvK m φ (cs.headD NN) k → bl N J NN cs m φ k = true →
    NoSol N NN cs m φ 2 := by
  intro cs
  induction cs with
  | nil =>
    intro m φ k _ _ _ hk hinv h n T hA hcard hS
    obtain ⟨hT, _, _, _⟩ := hA
    obtain ⟨hmn, hnN, heq, _⟩ := hS
    simp only [bl, Nat.beq_eq] at h
    exact prK2_excl N m φ NN k hNN hk hinv h T (fun q hq => ⟨(hT q hq).1, by
      rcases (hT q hq).2.2 with h' | h'
      · simp at h'
      · exact h'⟩) hcard (by omega) (by omega)
  | cons p cs ih =>
    intro m φ k hg hm hφ hk hinv h n T hA hcard hS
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
      have hnode : nodeChk N J NN cs (m * p) (φ * (p - 1))
          (bl N J NN cs (m * p) (φ * (p - 1)) 2) = true := by
        rcases h1 with h1 | h1
        · exact absurd hgp h1
        · exact h1
      have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
      have := nodeChk_sound N J NN hN128 cs hgcs (m * p) (φ * (p - 1)) (Nat.mul_pos hm (by omega))
        (Nat.mul_pos hφ hp1) _ (fun hb => ih (m * p) (φ * (p - 1)) 2 hgcs (Nat.mul_pos hm (by omega))
          (Nat.mul_pos hφ hp1) (by norm_num) (fun K h2 hK => by omega) hb) hnode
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
      exact ih m φ _ hgcs hm hφ (by omega) (invK_mono (by omega) hhead hinv2) h2 n T
        ⟨fun q hq => ⟨(hT q hq).1, (hT q hq).2.1, by
        rcases (hT q hq).2.2 with h' | h'
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact absurd hq hpT
          · exact Or.inl h''
        · exact Or.inr h'⟩, hcop, hadm, hcm⟩ hcard hS'

set_option maxRecDepth 100000 in
theorem heavy :
    (cover 1995 5 PL = true) ∧ (okB NN PL = true) ∧ (okB NN (3 :: PL) = true) ∧
    (achk 3 NN PL 1 1 40 = true) ∧ (achk 4 NN (3 :: PL) 1 1 60 = true) ∧
    (bl (10 ^ 30) 1000 NN PL 1 1 2 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem PL_complete {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hN : p < NN) : p ∈ PL :=
  cover_sound 1995 5 PL heavy.1 p hp h5 (by unfold NN at hN; omega)

theorem good_PL : good NN PL := good_of_okB NN PL heavy.2.1

theorem good_PL3 : good NN (3 :: PL) := good_of_okB NN (3 :: PL) heavy.2.2.1

theorem achk_three : achk 3 NN PL 1 1 40 = true := heavy.2.2.2.1

theorem achk_four : achk 4 NN (3 :: PL) 1 1 60 = true := heavy.2.2.2.2.1

theorem bl_main : bl (10 ^ 30) 1000 NN PL 1 1 2 = true := heavy.2.2.2.2.2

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

theorem bound_of_bl (N J : ℕ) (hN128 : N < 2 ^ 128) (hb : bl N J NN PL 1 1 2 = true) {n : ℕ}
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
  apply bl_sound N J NN hN128 NN_two PL 1 1 2 good_PL (by norm_num) (by norm_num) (by norm_num)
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


/-- **Kernel-checked**: every composite `n > 1` with `φ(n) ∣ n - 1` exceeds `10^30`. -/
theorem lehmer_gt (n : ℕ) (hn : n > 1) (hc : ¬ Prime n) (h : Nat.totient n ∣ n - 1) :
    10 ^ 30 < n := by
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
    have : 10 ^ 30 < 23 ^ 41 := by norm_num
    omega
  · rcases multiplier_two hn hc' h with heq | hcard
    · exact bound_of_bl (10 ^ 30) 1000 (by norm_num) bl_main hn hc' h h3 heq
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
      have : 10 ^ 30 < 13 ^ 33 := by norm_num
      omega

end Lehmer
