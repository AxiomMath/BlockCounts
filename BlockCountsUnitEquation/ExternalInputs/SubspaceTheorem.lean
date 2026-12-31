/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# The explicit Subspace Theorem, as a hypothesis

`schmidt_subspace_effective` is a verbatim copy of the `Prop` of the same name in
`Statements.lean` of lsernau/abc-lean at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`
(package `Arithmetic`), where `Theorems.schmidt_subspace_effective` proves it. The library does not
import `Arithmetic` (a non-module package); every theorem that needs the explicit Subspace Theorem
takes `(hSub : schmidt_subspace_effective)` as an explicit hypothesis, and the `Discharge` library
supplies it.

This is Theorem 2.1 of Report 3 in Sernau's normalization: heights divided by `d = [K : ℚ]`,
exponent `3 n + 37` and the factor `(t + 1) ^ 4`.
-/

@[expose] public section

open Height NumberField Module

namespace BlockCountsUnitEquation

/-- **The subspace theorem with explicit bounds.** In the setting of
`schmidt_subspace_numberField`, for any `n`, let `d = [K : ℚ]` and `ε = 1 / (t + 1)`, and let `h` be
the absolute logarithmic height. Let the forms be taken from a set of `R` forms whose coefficient
vectors `l` have `h(1 : l) ≤ η`. Put
`C = 2 ^ ((16 (n + R + 1)) ^ (3 n + 37) (t + 1) ^ 4 (⌊log₂ ((d + 1) (t + 1))⌋ + 1) ^ 3)`. Let `H`
be a real number with `log H / d ≥ C (1 + η + log |disc K| + ∑_{v ∈ S} log N(v) / d)`. A point
`x ≠ 0` of relative height at most `H` with `∏ |Lᵢ x|_v / |x|_v ≤ H ^ (-n - ε)` lies on a hyperplane
`y ⬝ᵥ x = 0` over `K` with `h(y) ≤ 4 ^ n (n + 1) ^ 2 (1 + η)`. If `H` is the height of `x`, then
`log H / d = h(x)`: a solution of Schmidt's inequality has bounded height or lies on a hyperplane
of bounded height.
Vojta (1989) found effective subspaces that hold all but finitely many solutions; the classical
proofs do not bound the heights of the exceptions. -/
def schmidt_subspace_effective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ}
    (degree : finrank ℚ K = d) (forms : Finset (Fin n → K)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → K) / d ≤ η)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v))
    (t : ℕ) {x : Fin n → K} (hx : x ≠ 0) {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large :
      2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3) *
        (1 + η + Real.log |(discr K : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d) ≤ Real.log H / d),
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η)

/-! ### Fidelity of the normalization

These checks pin down what the objects in `schmidt_subspace_effective` mean, against Theorem 2.1
of Report 3. `mulHeight x` is the relative multiplicative height `H_K([x])`: the product over the
infinite places of `max_i |x_i|_w ^ (mult w)` times the product over all finite places of
`max_i |x_i|_v`, so `logHeight x / d` is the absolute height `h([x])` of the report (the
multiplicities `n_v = 1, 2` at the infinite places sum to `d`). A finite place `v` evaluates as the
normalized absolute value `|a|_v = N(𝔭_v) ^ (-ord_v a)`. -/

section Fidelity

variable {K : Type} [Field K] [NumberField K]

example {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    mulHeight x =
      (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
  NumberField.mulHeight_eq hx

example {n : ℕ} (x : Fin n → K) : logHeight x = Real.log (mulHeight x) := rfl

example : ∑ w : InfinitePlace K, w.mult = finrank ℚ K :=
  (NumberField.totalWeight_eq_sum_mult K).symm.trans (NumberField.totalWeight_eq_finrank K)

example (v : FinitePlace K) {x : NumberField.RingOfIntegers K} (hx : x ≠ 0) :
    v (x : K) * v.maximalIdeal.asIdeal.absNorm ^
      multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) = 1 :=
  FinitePlace.apply_mul_absNorm_pow_eq_one v hx

example (x : K) : logHeight₁ x = logHeight ![x, 1] := logHeight₁_eq_logHeight x

end Fidelity

end BlockCountsUnitEquation
