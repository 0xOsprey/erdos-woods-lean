# The Erdős–Woods Conjecture in Lean 4

A machine-verified Lean 4 (`v4.34.1`) formalization of the **Erdős–Woods conjecture**, structured with a clean separation of trust boundaries:

1. **Pure-Mathlib Conditional & Sharpness Layer ([`lean/ErdosWoodsConditional.lean`](lean/ErdosWoodsConditional.lean), 587 lines, zero `OAI` imports):**
   - Proves **unconditionally** that $`k = 2`$ fails infinitely often (`erdos_woods_k2_infinite`, starting at `(75, 1215)`).
   - Proves **conditionally** that any effective `abc` inequality at $`\varepsilon = 1/2`$ with constant $`C \ge 3`$ implies Langevin's theorem (`y + 1 < C^2`), finiteness of $`m`$-term pairs for all $`m \ge 3`$ (including the exact [`FormalConjectures/ErdosProblems/850.lean`](https://github.com/google-deepmind/formal-conjectures) predicate), and the full existential Erdős–Woods conjecture on $`\mathbb{N}`$ across `Nat.Prime`/`∣`, `Nat.primeFactors`, prime-divisor sets, and `radNat`.
2. **Unconditional Instantiation Layer ([`lean/ErdosWoods.lean`](lean/ErdosWoods.lean), 133 lines):**
   - Proves `cutoff_three_le : 3 ≤ cutoff (1 / 2)` and instantiates all theorems unconditionally from `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` in OpenAI's [`openai/math`](https://github.com/openai/math) (commit [`0a7d702`](https://github.com/openai/math/tree/0a7d702)).

Created by **0xOsprey** and **Antigravity**. · 📄 **[Full Paper (PDF)](paper/erdos_woods.pdf)**

---

## Verified Main Theorems

### 1. Pure-Mathlib Unconditional Sharpness & Conditional Core

In [`lean/ErdosWoodsConditional.lean`](lean/ErdosWoodsConditional.lean), importing **only Mathlib** (`3,213` build jobs, exit code `0`):

```lean
theorem erdos_woods_k2_pair_75_1215 :
    0 < (75 : ℕ) ∧ (75 : ℕ) < 1215 ∧
      (∀ i < 2, (75 + i).primeFactors = (1215 + i).primeFactors) ∧
      (∀ i < 2, ∀ p : ℕ, p.Prime → (p ∣ 75 + i ↔ p ∣ 1215 + i))

theorem erdos_woods_k2_infinite :
    {p : ℕ × ℕ |
      0 < p.1 ∧ p.1 < p.2 ∧ ∀ i < 2, ∀ q : ℕ, q.Prime → (q ∣ p.1 + i ↔ q ∣ p.2 + i)}.Infinite

theorem langevin_k3_bound_of_abc (C : ℕ) (hC : 3 ≤ C)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (C : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors) :
    y + 1 < C ^ 2

theorem erdos_850_solutions_finite_of_abc (C : ℕ) (hC : 3 ≤ C) ...
theorem erdos_woods_prime_dvd_of_abc (C : ℕ) (hC : 3 ≤ C) ...
```

### 2. Unconditional Theorems via `OAI.NumberTheory.ABC.Effective`

In [`lean/ErdosWoods.lean`](lean/ErdosWoods.lean) (`9,494` build jobs, exit code `0`, zero `sorry`s, zero custom axioms):

```lean
theorem cutoff_three_le : 3 ≤ cutoff (1 / 2)

theorem langevin_k3_bound (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
    (hpf : ∀ i < 3, (x + i).primeFactors = (y + i).primeFactors) :
    y + 1 < (cutoff (1 / 2)) ^ 2

theorem erdos_850_solutions_finite :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
      p.1.primeFactors = p.2.primeFactors ∧
      (p.1 + 1).primeFactors = (p.2 + 1).primeFactors ∧
      (p.1 + 2).primeFactors = (p.2 + 2).primeFactors}.Finite

theorem erdos_woods_conjecture :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y

theorem erdos_woods_conjecture_prime_dvd :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, ∀ p : ℕ, p.Prime → (p ∣ x + i ↔ p ∣ y + i)) → x = y

theorem erdos_woods_conjecture_radical :
    ∃ k : ℕ, 0 < k ∧
      ∀ x y : ℕ, (∀ i < k, radical (x + i) = radical (y + i)) → x = y
```

*(Also exported: `radical_dvd_sub_of_primeFactors_eq`, `langevin_k3_finite`, `langevin_ge3_finite`, `erdos_woods_conjecture_pos`, `erdos_woods_conjecture_le`, `erdos_woods_conjecture_prime_dvd_le`, and `erdos_woods_conjecture_primeSet`.)*

---

## Kernel Axiom Verification (`#print axioms`) & Honest Scope

All exported theorems compile on Lean `v4.34.1` with **0 `sorry`s** and **0 custom axioms** — strictly `[propext, Classical.choice, Quot.sound]`:

```text
CONDITIONAL_BUILD_EXIT_CODE=0
BUILD_EXIT_CODE=0
'OAI.NumberTheory.ABC.Effective.erdos_woods_k2_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_850_solutions_finite_of_abc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_prime_dvd_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.langevin_k3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.langevin_k3_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.langevin_ge3_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_850_solutions_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture_prime_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture_prime_dvd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture_primeSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture_radical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OAI.NumberTheory.ABC.Effective.erdos_woods_conjecture_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.ABC.Effective.explicit_abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOMS_EXIT_CODE=0
```

### Trust Boundary & Distinction from Erdős Problem #850
- **Trust Boundary:** `ErdosWoodsConditional.lean` trusts **only Lean 4 + Mathlib**; `ErdosWoods.lean` trusts `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` from `openai/math` commit `0a7d702`.
- **Erdős #850:** Because `cutoff (1 / 2)` is a symbolic 4-level exponential tower, `erdos_woods_conjecture*` settles the full existential Erdős–Woods conjecture ($`\exists k`$) and `erdos_850_solutions_finite` proves finiteness of $`k = 3`$ solutions, rather than ruling out $`k = 3`$ pairs altogether.

---

## Proof Summary

1. **`k = 2` Infinitude (`erdos_woods_k2_infinite`):** `k2Witness r = (2^(r+2) - 2, 2^(r+2) * (2^(r+2) - 2))` satisfies $`y + 1 = (x + 1)^2`$ and shares even factors, giving infinitely many $`k = 2`$ pairs.
2. **Conditional Langevin Bound (`langevin_k3_bound_of_abc`):** For any $`k = 3`$ pair $`1 \le x < y`$, every prime dividing $`y(y+1)(y+2)`$ divides $`y - x`$, so $`R := \mathrm{rad}(y(y+1)(y+2)) \mid (y - x)`$ and $`R < y + 1`$. Applying `abc` at $`\varepsilon = 1/2`$ to $`(a, b, c) = (y(y+2),\; 1,\; (y+1)^2)`$ gives $`(y+1)^4 \le C^2 R^3 < C^2 (y+1)^3`$, hence $`y + 1 < C^2`$.
3. **Bertrand Contradiction & Boundary Cases:** Choosing $`k = C^2 + 1`$ produces a Bertrand prime $`p \in (y, 2y]`$ at offset $`i = p - y < k`$, forcing $`p \mid x + i < p`$ (`Nat.exists_prime_lt_and_le_two_mul`). The $`x = 0`$ and $`x = 1`$ boundary cases are closed separately across all four formulations.

---

## Repository Contents

| Path | Lines | Purpose |
| :--- | ---: | :--- |
| [`lean/ErdosWoodsConditional.lean`](lean/ErdosWoodsConditional.lean) | 587 | Pure-Mathlib conditional `abc ⇒ Erdős–Woods` + unconditional `k = 2` infinitude |
| [`lean/ErdosWoods.lean`](lean/ErdosWoods.lean) | 133 | Unconditional instantiation via `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` |
| [`paper/erdos_woods.pdf`](paper/erdos_woods.pdf) | 3 pp. | Compiled publication PDF |
| [`paper/erdos_woods.tex`](paper/erdos_woods.tex) | 212 | LaTeX write-up (`amsart`) |
| [`paper/erdos_woods.md`](paper/erdos_woods.md) | 31 | Concise research summary |
| [`verify/verify_erdos_woods.py`](verify/verify_erdos_woods.py) | 172 | Standalone stdlib Python exhaustive checks on `(75, 1215)`, `k = 2` family, `x = 0`, and Bertrand witnesses |

---

## Reproducing the Lean 4 Verification

1. **Pure-Mathlib check** (requires only Lean `v4.34.1` + Mathlib inside `OAI.NumberTheory.ABC.Effective` namespace, or copy both files into `openai/math` `0a7d702`):

```bash
git clone https://github.com/openai/math.git
cd math
git checkout 0a7d702
cp /path/to/erdos-woods-lean/lean/*.lean lean/OAI/NumberTheory/ABC/Effective/
cd lean
lake build OAI.NumberTheory.ABC.Effective.ErdosWoodsConditional
lake build OAI.NumberTheory.ABC.Effective.ErdosWoods
```

2. Run the standalone Python cross-check script:

```bash
python3 verify/verify_erdos_woods.py
```
