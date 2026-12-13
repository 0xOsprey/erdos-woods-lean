module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic

/-! # Conditional Erdős–Woods Conjecture and Unconditional `k = 2` Sharpness

This module is **100% pure Mathlib** (zero `OAI` imports) and establishes:

1. **Unconditional `k = 2` sharpness (non-vacuity):**
   - `erdos_woods_k2_pair_75_1215`: the classic pair `(75, 1215)` shares prime divisors on `i < 2`
     (both in `Nat.primeFactors` and prime-divisibility form).
   - `erdos_woods_k2_infinite`: infinitely many pairs `(x, y)` with `0 < x < y` share all prime
     divisors on `i < 2`, witnessed by `r ↦ (2^(r+2) - 2, 2^(r+2) * (2^(r+2) - 2))`.
   - `erdos_woods_k2_primeFactors_infinite`: the same infinitude in `Nat.primeFactors` form.

2. **Conditional Langevin and full Erdős–Woods theorems:**
   Parameterized by any integer constant `C ≥ 3` satisfying the effective `abc` bound at `ε = 1/2`:
   `∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → (c : ℝ) ≤ C * (radNat (a * b * c))^(3/2)`:
   - `langevin_k3_bound_of_abc`: `y + 1 < C ^ 2` for `k = 3` pairs `1 ≤ x < y`.
   - `langevin_k3_finite_of_abc`: finiteness of `k = 3` Erdős–Woods pairs.
   - `langevin_ge3_finite_of_abc`: finiteness of `m`-term pairs for every `m ≥ 3`.
   - `erdos_850_solutions_finite_of_abc`: finiteness in the exact `FormalConjectures/ErdosProblems/850.lean`
     predicate (`x ≠ y` without ordering or positivity assumptions).
   - `erdos_woods_primeFactors_of_abc`, `erdos_woods_primeFactors_le_of_abc`: full Erdős–Woods
     conjecture on `ℕ` in `Nat.primeFactors` form (`< k` and `≤ k`).
   - `erdos_woods_prime_dvd_of_abc`, `erdos_woods_prime_dvd_le_of_abc`: pure first-order
     arithmetic formulations using only `Nat.Prime` and `∣` (`< k` and `≤ k`).
   - `erdos_woods_primeSet_of_abc`, `erdos_woods_radNat_of_abc`: prime-set and radical formulations.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective

/-- The radical of a natural number: the product of its distinct prime factors (`radNat 0 = radNat 1 = 1`). -/
def radNat (n : ℕ) : ℕ :=
  n.primeFactors.prod id

private theorem prime_dvd_pow_iff {p a k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ∣ a ^ k ↔ p ∣ a := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pow_succ]
    rcases k with _ | k
    · simp
    · rw [hp.dvd_mul, ih (Nat.succ_pos k), or_self]

private theorem coprime_prod_id_of_prime {a : ℕ} (ha : Nat.Prime a) (s : Finset ℕ)
    (has : a ∉ s) (hp : ∀ p ∈ s, Nat.Prime p) :
    Nat.Coprime a (s.prod id) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Nat.coprime_one_right a
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb]
    have hb_prime : Nat.Prime b := hp b (Finset.mem_insert_self b s)
    have hab : a ≠ b := fun h => has (by rw [h]; exact Finset.mem_insert_self b s)
    exact Nat.Coprime.mul_right ((Nat.coprime_primes ha hb_prime).mpr hab)
      (ih (fun h => has (Finset.mem_insert_of_mem h))
        (fun p hp' => hp p (Finset.mem_insert_of_mem hp')))

private theorem prod_id_dvd_of_prime_dvd (s : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ n) :
    s.prod id ∣ n := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one_dvd n
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hp a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ n := hd a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp' => hp p (Finset.mem_insert_of_mem hp')
    have hs_dvd : s.prod id ∣ n := ih hs_prime (fun p hp' => hd p (Finset.mem_insert_of_mem hp'))
    have hcop : Nat.Coprime a (s.prod id) := coprime_prod_id_of_prime ha_prime s ha hs_prime
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private theorem exists_dvd_of_prime_dvd_prod_id {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ)
    (h : p ∣ s.prod id) : ∃ q ∈ s, p ∣ q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private theorem primeFactors_eq_of_prod_id_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hrad : a.primeFactors.prod id = b.primeFactors.prod id) :
    a.primeFactors = b.primeFactors := by
  have sub : ∀ u v : ℕ, 0 < u → 0 < v →
      u.primeFactors.prod id = v.primeFactors.prod id →
      u.primeFactors ⊆ v.primeFactors := by
    intro u v hu hv huv p hp_mem
    have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_rad : p ∣ u.primeFactors.prod id := Finset.dvd_prod_of_mem id hp_mem
    rw [huv] at hp_rad
    obtain ⟨q, hq_mem, hpq⟩ := exists_dvd_of_prime_dvd_prod_id hp v.primeFactors hp_rad
    have hq : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    rcases (Nat.dvd_prime hq).mp hpq with h1 | hq_eq
    · exact absurd h1 hp.ne_one
    · rw [hq_eq]
      exact hq_mem
  exact Finset.Subset.antisymm (sub a b ha hb hrad) (sub b a hb ha hrad.symm)

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private def k2Witness (r : ℕ) : ℕ × ℕ :=
  (2 ^ (r + 2) - 2, 2 ^ (r + 2) * (2 ^ (r + 2) - 2))

private theorem k2Witness_mem (r : ℕ) :
    0 < (k2Witness r).1 ∧ (k2Witness r).1 < (k2Witness r).2 ∧
      ∀ i < 2, ∀ q : ℕ, q.Prime → (q ∣ (k2Witness r).1 + i ↔ q ∣ (k2Witness r).2 + i) := by
  dsimp [k2Witness]
  set m : ℕ := 2 ^ (r + 2)
  have hm_eq4 : m = 4 * 2 ^ r := by
    change 2 ^ (r + 2) = 4 * 2 ^ r
    rw [pow_add]
    ring
  have hpow_pos : 0 < 2 ^ r := pow_pos (by decide) r
  have hm_ge4 : 4 ≤ m := by omega
  set a : ℕ := m - 2
  have ha_ge2 : 2 ≤ a := by omega
  have ha_pos : 0 < a := by omega
  have ha_lt_b : a < m * a := by nlinarith
  set k : ℕ := 2 ^ (r + 1)
  have hk_pos : 0 < k := pow_pos (by decide) (r + 1)
  have hm_even : m = 2 * k := by
    change 2 ^ (r + 2) = 2 * 2 ^ (r + 1)
    rw [pow_succ]
    ring
  have h2_dvd_a : 2 ∣ a := ⟨k - 1, by omega⟩
  refine ⟨ha_pos, ha_lt_b, fun i hi q hq => ?_⟩
  rcases i with _ | _ | i
  · simp only [add_zero]
    constructor
    · intro hqa
      exact dvd_mul_of_dvd_right hqa m
    · intro hqma
      rcases hq.dvd_mul.mp hqma with hqm | hqa
      · have hq2 : q ∣ 2 := (prime_dvd_pow_iff hq (by omega)).mp hqm
        rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with h1 | rfl
        · exact absurd h1 hq.ne_one
        · exact h2_dvd_a
      · exact hqa
  · have hm_eq : m = a + 2 := by omega
    have hb1 : m * a + 1 = (a + 1) ^ 2 := by
      rw [hm_eq]
      ring
    rw [hb1]
    exact (prime_dvd_pow_iff hq (by decide)).symm
  · omega

private theorem k2Witness_fst_gt (r : ℕ) : r < (k2Witness r).1 := by
  have hpow : r + 1 ≤ 2 ^ r := succ_le_two_pow r
  have hm_eq4 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  change r < 2 ^ (r + 2) - 2
  omega

/-! ### Unconditional `k = 2` sharpness -/

/-- Explicit witness `(75, 1215)` showing `k = 2` is not sufficient for Erdős–Woods
(both in `Nat.primeFactors` form and in prime-divisibility form). -/
theorem erdos_woods_k2_pair_75_1215 :
    0 < (75 : ℕ) ∧ (75 : ℕ) < 1215 ∧
      (∀ i < 2, (75 + i).primeFactors = (1215 + i).primeFactors) ∧
      (∀ i < 2, ∀ p : ℕ, p.Prime → (p ∣ 75 + i ↔ p ∣ 1215 + i)) := by
  have h75 : ∀ p : ℕ, p.Prime → (p ∣ 75 ↔ p = 3 ∨ p = 5) := by
    intro p hp
    rw [show (75 : ℕ) = 3 * 5 ^ 2 by norm_num, hp.dvd_mul,
      prime_dvd_pow_iff hp (by decide),
      Nat.dvd_prime (by norm_num : Nat.Prime 3),
      Nat.dvd_prime (by norm_num : Nat.Prime 5)]
    have := hp.ne_one
    tauto
  have h1215 : ∀ p : ℕ, p.Prime → (p ∣ 1215 ↔ p = 3 ∨ p = 5) := by
    intro p hp
    rw [show (1215 : ℕ) = 3 ^ 5 * 5 by norm_num, hp.dvd_mul,
      prime_dvd_pow_iff hp (by decide),
      Nat.dvd_prime (by norm_num : Nat.Prime 3),
      Nat.dvd_prime (by norm_num : Nat.Prime 5)]
    have := hp.ne_one
    tauto
  have h76 : ∀ p : ℕ, p.Prime → (p ∣ 76 ↔ p = 2 ∨ p = 19) := by
    intro p hp
    rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num, hp.dvd_mul,
      prime_dvd_pow_iff hp (by decide),
      Nat.dvd_prime Nat.prime_two,
      Nat.dvd_prime (by norm_num : Nat.Prime 19)]
    have := hp.ne_one
    tauto
  have h1216 : ∀ p : ℕ, p.Prime → (p ∣ 1216 ↔ p = 2 ∨ p = 19) := by
    intro p hp
    rw [show (1216 : ℕ) = 2 ^ 6 * 19 by norm_num, hp.dvd_mul,
      prime_dvd_pow_iff hp (by decide),
      Nat.dvd_prime Nat.prime_two,
      Nat.dvd_prime (by norm_num : Nat.Prime 19)]
    have := hp.ne_one
    tauto
  have hdvd : ∀ i < 2, ∀ p : ℕ, p.Prime → (p ∣ 75 + i ↔ p ∣ 1215 + i) := by
    intro i hi p hp
    rcases i with _ | _ | i
    · simpa using (h75 p hp).trans (h1215 p hp).symm
    · simpa using (h76 p hp).trans (h1216 p hp).symm
    · omega
  have hpf : ∀ i < 2, (75 + i).primeFactors = (1215 + i).primeFactors := by
    intro i hi
    ext p
    simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hp, hpx, _⟩
      exact ⟨hp, (hdvd i hi p hp).mp hpx, by omega⟩
    · rintro ⟨hp, hpy, _⟩
      exact ⟨hp, (hdvd i hi p hp).mpr hpy, by omega⟩
  exact ⟨by decide, by decide, hpf, hdvd⟩

/-- Unconditional infinitude of `k = 2` Erdős–Woods pairs (prime-divisibility formulation),
witnessed by `r ↦ (2^(r+2) - 2, 2^(r+2) * (2^(r+2) - 2))`. -/
theorem erdos_woods_k2_infinite :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 2, ∀ q : ℕ, q.Prime → (q ∣ p.1 + i ↔ q ∣ p.2 + i)}.Infinite := by
  intro hfin
  let M : ℕ := hfin.toFinset.sup Prod.fst
  have hmem : k2Witness (M + 1) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (k2Witness_mem (M + 1))
  have hle : (k2Witness (M + 1)).1 ≤ M := Finset.le_sup hmem
  have hlt : M + 1 < (k2Witness (M + 1)).1 := k2Witness_fst_gt (M + 1)
  omega

/-- Unconditional infinitude of `k = 2` Erdős–Woods pairs (`Nat.primeFactors` formulation). -/
theorem erdos_woods_k2_primeFactors_infinite :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 2, (p.1 + i).primeFactors = (p.2 + i).primeFactors}.Infinite := by
  intro hfin
  apply erdos_woods_k2_infinite
  refine hfin.subset ?_
  rintro ⟨x, y⟩ ⟨hx, hxy, hdvd⟩
  refine ⟨hx, hxy, fun i hi => ?_⟩
  ext p
  simp only [Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨hp, hpx, _⟩
    exact ⟨hp, (hdvd i hi p hp).mp hpx, by omega⟩
  · rintro ⟨hp, hpy, _⟩
    exact ⟨hp, (hdvd i hi p hp).mpr hpy, by omega⟩

/-! ### Conditional Langevin and Erdős–Woods from effective `abc` at `ε = 1/2` -/

/-- For any `k = 3` Erdős–Woods pair `(x, y)` with `1 ≤ x < y`, the radical of
`y * (y + 1) * (y + 2)` divides `y - x`. -/
theorem primeFactors_prod_dvd_sub_of_primeFactors_eq (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors) :
    (y * (y + 1) * (y + 2)).primeFactors.prod id ∣ y - x := by
  refine prod_id_dvd_of_prime_dvd _ (y - x) ?_ ?_
  · intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  · intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hp_dvd, _⟩
    have hy_pos : 0 < y := by omega
    have dvd_sub_of_dvd_add : ∀ i < 3, p ∣ y + i → p ∣ y - x := by
      intro i hi hpi
      have hmem_y : p ∈ (y + i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hpi, by omega⟩
      rw [← hpf i hi] at hmem_y
      have hxi : p ∣ x + i := (Nat.mem_primeFactors.mp hmem_y).2.1
      rw [show y + i = (x + i) + (y - x) by omega] at hpi
      exact (Nat.dvd_add_right hxi).mp hpi
    rcases hp_prime.dvd_mul.mp hp_dvd with h01 | h2
    · rcases hp_prime.dvd_mul.mp h01 with h0 | h1
      · exact dvd_sub_of_dvd_add 0 (by decide) (by simpa using h0)
      · exact dvd_sub_of_dvd_add 1 (by decide) h1
    · exact dvd_sub_of_dvd_add 2 (by decide) h2

/-- Conditional Langevin upper bound for `k = 3`: given an effective `abc` bound at `ε = 1/2`
with constant `C ≥ 3`, every `k = 3` pair `1 ≤ x < y` satisfies `y + 1 < C ^ 2`. -/
theorem langevin_k3_bound_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors) :
    y + 1 < C ^ 2 := by
  have hy_pos : 0 < y := by omega
  have h_abc := habc (y * (y + 2)) 1 ((y + 1) ^ 2)
    (by positivity) Nat.one_pos (by ring) (Nat.coprime_one_right _)
  have hpf_eq : (y * (y + 2) * 1 * (y + 1) ^ 2).primeFactors =
      (y * (y + 1) * (y + 2)).primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, mul_one, sq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      refine ⟨hp, ?_, by positivity⟩
      rcases hp.dvd_mul.mp hdvd with h12 | h34
      · rcases hp.dvd_mul.mp h12 with hy | hy2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy _) _
        · exact dvd_mul_of_dvd_right hy2 _
      · rcases hp.dvd_mul.mp h34 with hy1 | hy1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy1 _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy1 _) _
    · rintro ⟨hp, hdvd, _⟩
      refine ⟨hp, ?_, by positivity⟩
      rcases hp.dvd_mul.mp hdvd with h01 | h2
      · rcases hp.dvd_mul.mp h01 with hy | hy1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hy1 _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
  rw [hpf_eq] at h_abc
  set R : ℕ := (y * (y + 1) * (y + 2)).primeFactors.prod id
  have hRdvd : R ∣ y - x := primeFactors_prod_dvd_sub_of_primeFactors_eq x y hx hxy hpf
  have hR_le : R ≤ y - x := Nat.le_of_dvd (by omega) hRdvd
  have hR_lt : R < y + 1 := by omega
  push_cast at h_abc
  have hsq : (((y : ℝ) + 1) ^ 2) ^ 2 ≤ ((C : ℝ) * (R : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_abc 2
  have hrpow : ((R : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (R : ℝ) ^ (3 : ℕ) := by
    conv_lhs =>
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsub : (0 : ℝ) < (y + 1 : ℝ) - (R : ℝ) := sub_pos.mpr (by exact_mod_cast hR_lt)
  have hR3 : (R : ℝ) ^ 3 < (y + 1 : ℝ) ^ 3 := by
    have hfac : (y + 1 : ℝ) ^ 3 - (R : ℝ) ^ 3 =
        ((y + 1 : ℝ) - (R : ℝ)) * ((y + 1 : ℝ) ^ 2 + (y + 1 : ℝ) * (R : ℝ) + (R : ℝ) ^ 2) := by
      ring
    have hpos : (0 : ℝ) < ((y + 1 : ℝ) - (R : ℝ)) *
        ((y + 1 : ℝ) ^ 2 + (y + 1 : ℝ) * (R : ℝ) + (R : ℝ) ^ 2) := by
      positivity
    linarith
  have hC_pos : 0 < C := by omega
  have hmul : (y + 1 : ℝ) * (y + 1 : ℝ) ^ 3 < (C : ℝ) ^ 2 * (y + 1 : ℝ) ^ 3 := by
    calc (y + 1 : ℝ) * (y + 1 : ℝ) ^ 3
        = (((y : ℝ) + 1) ^ 2) ^ 2 := by ring
      _ ≤ ((C : ℝ) * (R : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := hsq
      _ = (C : ℝ) ^ 2 * (R : ℝ) ^ 3 := by rw [mul_pow, hrpow]
      _ < (C : ℝ) ^ 2 * (y + 1 : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left hR3 (pow_pos (Nat.cast_pos.mpr hC_pos) 2)
  have hltR : (y + 1 : ℝ) < (C : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_right hmul (by positivity)
  exact_mod_cast hltR

/-- Conditional finiteness of `k = 3` Erdős–Woods pairs (Langevin's theorem). -/
theorem langevin_k3_finite_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 3, (p.1 + i).primeFactors = (p.2 + i).primeFactors}.Finite := by
  refine (Finset.Ico 1 (C ^ 2) ×ˢ Finset.Ico 1 (C ^ 2)).finite_toSet.subset ?_
  rintro ⟨x, y⟩ ⟨hx, hxy, hpf⟩
  have hbound : y + 1 < C ^ 2 := langevin_k3_bound_of_abc C hC habc x y hx hxy hpf
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨hx, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Conditional finiteness of `m`-term Erdős–Woods pairs for all `m ≥ 3`. -/
theorem langevin_ge3_finite_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    (m : ℕ) (hm : 3 ≤ m) :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < m, (p.1 + i).primeFactors = (p.2 + i).primeFactors}.Finite := by
  refine (langevin_k3_finite_of_abc C hC habc).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hxy, hpf⟩
  exact ⟨hx, hxy, fun i hi => hpf i (by omega)⟩

private theorem primeFactors_eq_of_zero {k y : ℕ} (hk : 2 ≤ k)
    (hpf : ∀ i < k, (0 + i).primeFactors = (y + i).primeFactors) : y = 0 := by
  by_contra hy0
  have h0 : (0 : ℕ).primeFactors = y.primeFactors := by simpa using hpf 0 (by omega)
  have hy_empty : y.primeFactors = ∅ := by simpa [Nat.primeFactors_zero] using h0.symm
  have hy1 : y = 1 := by
    by_contra hy1
    have hmem : Nat.minFac y ∈ y.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hy1, Nat.minFac_dvd y, hy0⟩
    rw [hy_empty] at hmem
    simp at hmem
  have h1 : (1 : ℕ).primeFactors = (2 : ℕ).primeFactors := by
    simpa [hy1] using hpf 1 (by omega)
  have h2mem : 2 ∈ (2 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩
  rw [← h1] at h2mem
  have h2dvd : 2 ∣ 1 := (Nat.mem_primeFactors.mp h2mem).2.1
  exact absurd (Nat.le_of_dvd (by decide) h2dvd) (by decide)

/-- Conditional finiteness for the exact `FormalConjectures/ErdosProblems/850.lean` predicate. -/
theorem erdos_850_solutions_finite_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
      p.1.primeFactors = p.2.primeFactors ∧
      (p.1 + 1).primeFactors = (p.2 + 1).primeFactors ∧
      (p.1 + 2).primeFactors = (p.2 + 2).primeFactors}.Finite := by
  refine (Finset.Ico 0 (C ^ 2) ×ˢ Finset.Ico 0 (C ^ 2)).finite_toSet.subset ?_
  rintro ⟨x, y⟩ ⟨hne, h0, h1, h2⟩
  have hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors := by
    intro i hi
    rcases i with _ | _ | _ | i
    · simpa using h0
    · exact h1
    · exact h2
    · omega
  have hx0 : x ≠ 0 := by
    intro hx
    subst hx
    exact hne (primeFactors_eq_of_zero (by omega) hpf).symm
  have hy0 : y ≠ 0 := by
    intro hy
    subst hy
    exact hne (primeFactors_eq_of_zero (by omega) (fun i hi => (hpf i hi).symm))
  have hbound : x < C ^ 2 ∧ y < C ^ 2 := by
    rcases lt_trichotomy x y with hxy | hxy_eq | hyx
    · have hb := langevin_k3_bound_of_abc C hC habc x y (by omega) hxy hpf
      omega
    · exact absurd hxy_eq hne
    · have hb := langevin_k3_bound_of_abc C hC habc y x (by omega) hyx
        (fun i hi => (hpf i hi).symm)
      omega
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨Nat.zero_le x, hbound.1⟩, ⟨Nat.zero_le y, hbound.2⟩⟩

private theorem erdos_woods_pos_bound_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hpf : ∀ i < C ^ 2 + 1, (x + i).primeFactors = (y + i).primeFactors) :
    x = y := by
  have hk3 : 3 ≤ C ^ 2 + 1 := by nlinarith
  have hlt : ∀ a b : ℕ, 0 < a → 0 < b → a < b →
      (∀ i < C ^ 2 + 1, (a + i).primeFactors = (b + i).primeFactors) → False := by
    intro a b ha hb hab hpf'
    have hbound : b + 1 < C ^ 2 :=
      langevin_k3_bound_of_abc C hC habc a b ha hab (fun i hi => hpf' i (by omega))
    obtain ⟨p, hp_prime, hbp, hp2b⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
    set i : ℕ := p - b
    have hi_lt : i < C ^ 2 + 1 := by omega
    have hbi : b + i = p := by omega
    have hp_mem_p : p ∈ p.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_rfl, hp_prime.ne_zero⟩
    have hp_mem_a : p ∈ (a + i).primeFactors := by
      rw [hpf' i hi_lt, hbi]
      exact hp_mem_p
    have hp_dvd : p ∣ a + i := (Nat.mem_primeFactors.mp hp_mem_a).2.1
    have hp_le : p ≤ a + i := Nat.le_of_dvd (by omega) hp_dvd
    omega
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd hxy (fun h => hlt x y hx hy h hpf)
  · rfl
  · exact absurd hyx (fun h => hlt y x hy hx h (fun i hi => (hpf i hi).symm))

/-- Conditional positive Erdős–Woods conjecture. -/
theorem erdos_woods_pos_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, 0 < x → 0 < y →
        (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  ⟨C ^ 2 + 1, Nat.succ_pos _, erdos_woods_pos_bound_of_abc C hC habc⟩

/-- Conditional full Erdős–Woods conjecture on `ℕ` (`Nat.primeFactors` form, `< k`). -/
theorem erdos_woods_primeFactors_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y := by
  refine ⟨C ^ 2 + 1, Nat.succ_pos _, ?_⟩
  have hk2 : 2 ≤ C ^ 2 + 1 := by nlinarith
  intro x y hpf
  by_cases hx : x = 0
  · subst hx
    exact (primeFactors_eq_of_zero hk2 hpf).symm
  · by_cases hy : y = 0
    · subst hy
      exact primeFactors_eq_of_zero hk2 (fun i hi => (hpf i hi).symm)
    · exact erdos_woods_pos_bound_of_abc C hC habc x y (by omega) (by omega) hpf

/-- Conditional full Erdős–Woods conjecture on `ℕ` (`Nat.primeFactors` form, closed interval `≤ k`). -/
theorem erdos_woods_primeFactors_le_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, ∀ x y : ℕ, (∀ i ≤ k, (x + i).primeFactors = (y + i).primeFactors) → x = y := by
  obtain ⟨k, hk, h⟩ := erdos_woods_primeFactors_of_abc C hC habc
  exact ⟨k - 1, fun x y hxy => h x y fun i hi => hxy i (by omega)⟩

private theorem eq_zero_of_prime_dvd_zero {k y : ℕ} (hk : 0 < k)
    (hdvd : ∀ i < k, ∀ p : ℕ, p.Prime → (p ∣ 0 + i ↔ p ∣ y + i)) : y = 0 := by
  by_contra hy0
  obtain ⟨p, hp_prime, hyp, _⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
  have h0 := (hdvd 0 hk p hp_prime).mp (dvd_zero p)
  simp only [add_zero] at h0
  have hle : p ≤ y := Nat.le_of_dvd (by omega) h0
  omega

/-- Conditional pure first-order arithmetic Erdős–Woods conjecture using only `Nat.Prime` and `∣`. -/
theorem erdos_woods_prime_dvd_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y := by
  refine ⟨C ^ 2 + 1, Nat.succ_pos _, ?_⟩
  intro x y hdvd
  by_cases hx : x = 0
  · subst hx
    exact (eq_zero_of_prime_dvd_zero (Nat.succ_pos _) hdvd).symm
  · by_cases hy : y = 0
    · subst hy
      exact eq_zero_of_prime_dvd_zero (Nat.succ_pos _) (fun i hi p hp => (hdvd i hi p hp).symm)
    · refine erdos_woods_pos_bound_of_abc C hC habc x y (by omega) (by omega) fun i hi => ?_
      ext p
      simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp, hpx, _⟩
        exact ⟨hp, (hdvd i hi p hp).mp hpx, by omega⟩
      · rintro ⟨hp, hpy, _⟩
        exact ⟨hp, (hdvd i hi p hp).mpr hpy, by omega⟩

/-- Conditional pure first-order arithmetic Erdős–Woods conjecture on a closed interval `i ≤ k`. -/
theorem erdos_woods_prime_dvd_le_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, ∀ x y : ℕ, (∀ i ≤ k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y := by
  obtain ⟨k, hk, h⟩ := erdos_woods_prime_dvd_of_abc C hC habc
  exact ⟨k - 1, fun x y hxy => h x y fun i hi => hxy i (by omega)⟩

/-- Conditional Erdős–Woods conjecture in terms of the set of prime divisors `{p : ℕ | p.Prime ∧ p ∣ n}`. -/
theorem erdos_woods_primeSet_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, {p : ℕ | p.Prime ∧ p ∣ x + i} = {p : ℕ | p.Prime ∧ p ∣ y + i}) → x = y := by
  obtain ⟨k, hk, h⟩ := erdos_woods_prime_dvd_of_abc C hC habc
  refine ⟨k, hk, fun x y hset => h x y fun i hi p hp => ?_⟩
  have := Set.ext_iff.mp (hset i hi) p
  simpa [hp] using this

private theorem prod_id_eq_of_zero {k y : ℕ} (hk : 2 ≤ k)
    (hrad : ∀ i < k, (0 + i).primeFactors.prod id = (y + i).primeFactors.prod id) : y = 0 := by
  by_contra hy0
  have h0 : (0 : ℕ).primeFactors.prod id = y.primeFactors.prod id := by
    simpa using hrad 0 (by omega)
  have hrad0 : (0 : ℕ).primeFactors.prod id = 1 := by simp [Nat.primeFactors_zero]
  have hy_rad : y.primeFactors.prod id = 1 := by rw [← h0, hrad0]
  have hy1 : y = 1 := by
    by_contra hy1
    have hp_min : Nat.Prime (Nat.minFac y) := Nat.minFac_prime hy1
    have hmem : Nat.minFac y ∈ y.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_min, Nat.minFac_dvd y, hy0⟩
    have hdvd : Nat.minFac y ∣ y.primeFactors.prod id := Finset.dvd_prod_of_mem id hmem
    rw [hy_rad] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp_min.two_le; omega)
  have h1 : (1 : ℕ).primeFactors.prod id = (2 : ℕ).primeFactors.prod id := by
    simpa [hy1] using hrad 1 (by omega)
  have hrad1 : (1 : ℕ).primeFactors.prod id = 1 := by simp [Nat.primeFactors_one]
  have h2mem : 2 ∈ (2 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩
  have h2dvd : 2 ∣ (2 : ℕ).primeFactors.prod id := Finset.dvd_prod_of_mem id h2mem
  rw [← h1, hrad1] at h2dvd
  exact absurd (Nat.le_of_dvd (by decide) h2dvd) (by decide)

/-- Conditional radical formulation of the Erdős–Woods conjecture on `ℕ`. -/
theorem erdos_woods_radNat_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, (x + i).primeFactors.prod id = (y + i).primeFactors.prod id) → x = y := by
  refine ⟨C ^ 2 + 1, Nat.succ_pos _, ?_⟩
  have hk2 : 2 ≤ C ^ 2 + 1 := by nlinarith
  intro x y hrad
  by_cases hx : x = 0
  · subst hx
    exact (prod_id_eq_of_zero hk2 hrad).symm
  · by_cases hy : y = 0
    · subst hy
      exact prod_id_eq_of_zero hk2 (fun i hi => (hrad i hi).symm)
    · exact erdos_woods_pos_bound_of_abc C hC habc x y (by omega) (by omega) fun i hi =>
        primeFactors_eq_of_prod_id_eq (by omega) (by omega) (hrad i hi)

end OAI.NumberTheory.ABC.Effective
