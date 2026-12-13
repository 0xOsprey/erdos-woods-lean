module

public import OAI.NumberTheory.ABC.Effective.Main
public import OAI.NumberTheory.ABC.Effective.ErdosWoodsConditional

/-! # Erdős–Woods Conjecture from Effective `abc`

Using the explicit `abc` inequality (`explicit_abc_bound`) at `δ = 1 / 2` and the pure Mathlib
module `OAI.NumberTheory.ABC.Effective.ErdosWoodsConditional`, we obtain unconditional proofs of:

1. `cutoff_three_le`: `3 ≤ cutoff (1 / 2)`.
2. `radical_dvd_sub_of_primeFactors_eq`: for `k = 3` Erdős–Woods pairs `(x, y)`,
   `radical (y * (y + 1) * (y + 2)) ∣ y - x`.
3. `langevin_k3_bound`: every `k = 3` pair satisfies `y + 1 < (cutoff (1 / 2)) ^ 2`.
4. `langevin_k3_finite`: finiteness of `k = 3` Erdős–Woods pairs (Langevin's theorem).
5. `langevin_ge3_finite`: finiteness of `m`-term Erdős–Woods pairs for every `m ≥ 3`.
6. `erdos_850_solutions_finite`: finiteness in the `FormalConjectures/ErdosProblems/850.lean`
   formulation (`x ≠ y` without ordering or positivity assumptions).
7. `erdos_woods_conjecture_pos`: the positive Erdős–Woods conjecture.
8. `erdos_woods_conjecture` & `erdos_woods_conjecture_le`: full Erdős–Woods on `ℕ` (`< k` and `≤ k`).
9. `erdos_woods_conjecture_prime_dvd` & `erdos_woods_conjecture_prime_dvd_le`: pure first-order
   arithmetic formulations using only `Nat.Prime` and `∣`.
10. `erdos_woods_conjecture_primeSet`: set-of-prime-divisors formulation.
11. `erdos_woods_conjecture_radical`: radical formulation on `ℕ`.

The unconditional `k = 2` sharpness results (`erdos_woods_k2_pair_75_1215`,
`erdos_woods_k2_infinite`, `erdos_woods_k2_primeFactors_infinite`) are publicly re-exported
from `OAI.NumberTheory.ABC.Effective.ErdosWoodsConditional`.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective

/-- Effective `abc` cutoff at `δ = 1 / 2` satisfies `3 ≤ cutoff (1 / 2)`. -/
theorem cutoff_three_le : 3 ≤ cutoff (1 / 2) := by
  unfold cutoff
  have hht : 0 < heightThreshold (eta (1 / 2)) := by
    unfold heightThreshold
    positivity
  have hm : heightThreshold (eta (1 / 2)) = (heightThreshold (eta (1 / 2)) - 1) + 1 := by omega
  rw [hm, pow_succ]
  have hp : 0 < 3 ^ (heightThreshold (eta (1 / 2)) - 1) := by positivity
  nlinarith

private theorem habc_half :
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff (1 / 2) : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  intro a b c ha hb hab hcop
  have h := explicit_abc_bound (1 / 2) (by norm_num) a b c ha hb hab hcop
  unfold radical at h
  have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [h12] at h
  exact h

/-- For any `k = 3` Erdős–Woods pair `(x, y)` with `1 ≤ x < y`, the radical of
`y * (y + 1) * (y + 2)` divides `y - x`. -/
theorem radical_dvd_sub_of_primeFactors_eq (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors) :
    radical (y * (y + 1) * (y + 2)) ∣ y - x := by
  unfold radical
  exact primeFactors_prod_dvd_sub_of_primeFactors_eq x y hx hxy hpf

/-- Effective Langevin upper bound for `k = 3`: every `k = 3` pair `(x, y)` with `1 ≤ x < y`
satisfies `y + 1 < (cutoff (1 / 2)) ^ 2`. -/
theorem langevin_k3_bound (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors) :
    y + 1 < (cutoff (1 / 2)) ^ 2 :=
  langevin_k3_bound_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half x y hx hxy hpf

/-- Finiteness of `k = 3` Erdős–Woods pairs (Langevin's theorem). -/
theorem langevin_k3_finite :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 3, (p.1 + i).primeFactors = (p.2 + i).primeFactors}.Finite :=
  langevin_k3_finite_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Finiteness of `m`-term Erdős–Woods pairs for every `m ≥ 3`. -/
theorem langevin_ge3_finite (m : ℕ) (hm : 3 ≤ m) :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < m, (p.1 + i).primeFactors = (p.2 + i).primeFactors}.Finite :=
  langevin_ge3_finite_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half m hm

/-- Finiteness of Erdős Problem 850 solutions (`FormalConjectures/ErdosProblems/850.lean`). -/
theorem erdos_850_solutions_finite :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
      p.1.primeFactors = p.2.primeFactors ∧
      (p.1 + 1).primeFactors = (p.2 + 1).primeFactors ∧
      (p.1 + 2).primeFactors = (p.2 + 2).primeFactors}.Finite :=
  erdos_850_solutions_finite_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Positive Erdős–Woods conjecture from effective `abc`. -/
theorem erdos_woods_conjecture_pos :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, 0 < x → 0 < y →
        (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  erdos_woods_pos_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Full Erdős–Woods conjecture on `ℕ` from effective `abc` (`Nat.primeFactors` form, `< k`). -/
theorem erdos_woods_conjecture :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  erdos_woods_primeFactors_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Full Erdős–Woods conjecture on `ℕ` from effective `abc` (`Nat.primeFactors` form, `≤ k`). -/
theorem erdos_woods_conjecture_le :
    ∃ k : ℕ, ∀ x y : ℕ, (∀ i ≤ k, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  erdos_woods_primeFactors_le_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Pure first-order arithmetic Erdős–Woods conjecture using only `Nat.Prime` and `∣` (`< k`). -/
theorem erdos_woods_conjecture_prime_dvd :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y :=
  erdos_woods_prime_dvd_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Pure first-order arithmetic Erdős–Woods conjecture using only `Nat.Prime` and `∣` (`≤ k`). -/
theorem erdos_woods_conjecture_prime_dvd_le :
    ∃ k : ℕ, ∀ x y : ℕ, (∀ i ≤ k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y :=
  erdos_woods_prime_dvd_le_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Prime-divisor set formulation of the Erdős–Woods conjecture on `ℕ`. -/
theorem erdos_woods_conjecture_primeSet :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, {p : ℕ | p.Prime ∧ p ∣ x + i} = {p : ℕ | p.Prime ∧ p ∣ y + i}) → x = y :=
  erdos_woods_primeSet_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

/-- Radical formulation of the Erdős–Woods conjecture on `ℕ` from effective `abc`. -/
theorem erdos_woods_conjecture_radical :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, radical (x + i) = radical (y + i)) → x = y := by
  simpa [radical] using erdos_woods_radNat_of_abc (cutoff (1 / 2)) cutoff_three_le habc_half

end OAI.NumberTheory.ABC.Effective
