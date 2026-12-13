# Formalizing the Erdős–Woods Conjecture in Lean 4 (Pure Mathlib Conditional + Effective `abc`)

**Authors:** 0xOsprey, Antigravity (`ErdosWoods.lean` built on `openai/math` commit `0a7d702`; `ErdosWoodsConditional.lean` 100% pure Mathlib)

## Overview

We present a machine-checked **Lean `v4.34.1`** formalization of the **Erdős–Woods conjecture** structured into two cleanly separated trust layers:

1. **100% Pure-Mathlib Layer (`lean/ErdosWoodsConditional.lean`, 587 lines, zero `OAI` imports):**
   - **Unconditional `k = 2` sharpness:** proves the explicit counterexample pair $`(75, 1215)`$ (`erdos_woods_k2_pair_75_1215`) and proves that there are **infinitely many** $`k = 2`$ Erdős–Woods pairs (`erdos_woods_k2_infinite`, `erdos_woods_k2_primeFactors_infinite`) via $`r \mapsto (2^{r+2} - 2,\; 2^{r+2}(2^{r+2} - 2))`$.
   - **Conditional Langevin bound (`langevin_k3_bound_of_abc`):** assuming any effective `abc` inequality at $`\varepsilon = 1/2`$ with constant $`C \ge 3`$, proves every $`k = 3`$ pair $`1 \le x < y`$ satisfies

$$
y + 1 < C^2
$$

by proving $`\mathrm{rad}(y(y+1)(y+2)) \mid (y - x)`$ and applying `abc` to the coprime triple $`(a, b, c) = (y(y+2),\; 1,\; (y+1)^2)`$.
   - **Conditional finiteness & full conjecture:** derives finiteness for all $`m \ge 3`$, finiteness in the exact `FormalConjectures/ErdosProblems/850.lean` predicate, and the full existential conjecture $`∃ k > 0`$ via **Bertrand's postulate** (`Nat.exists_prime_lt_and_le_two_mul`) across all four standard formulations (`Nat.Prime`/`∣`, `Nat.primeFactors`, prime-divisor sets, and `radNat`), handling the $`x = 0`$ and $`x = 1`$ boundary cases cleanly.

2. **Unconditional `openai/math` Layer (`lean/ErdosWoods.lean`, 133 lines):**
   - Proves `cutoff_three_le : 3 ≤ cutoff (1 / 2)` and instantiates `ErdosWoodsConditional` with `OAI.NumberTheory.ABC.Effective.explicit_abc_bound (1 / 2)` from commit `0a7d702`.

## Honest Mathematical Scope

- The effective bound `cutoff (1 / 2)` in `openai/math` is a symbolic 4-level exponential tower, so `erdos_woods_conjecture*` settles the full existential conjecture $`\exists k`$ and `erdos_850_solutions_finite` proves finiteness at $`k = 3`$, rather than ruling out $`k = 3`$ pairs altogether (Erdős Problem #850).

## Verification Summary

- `ErdosWoodsConditional.lean`: `3,213` pure-Mathlib jobs (`EXIT 0`), `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
- `ErdosWoods.lean`: `9,494` jobs (`EXIT 0`), `#print axioms` on all 14 exported theorems strictly `[propext, Classical.choice, Quot.sound]`.
- `verify/verify_erdos_woods.py`: `EXIT 0` (`ALL VERIFICATION CHECKS PASSED`).
