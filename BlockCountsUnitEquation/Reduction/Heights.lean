/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Specialization
public import BlockCountsUnitEquation.Reduction.HeightsComparable
public import BlockCountsUnitEquation.Reduction.HeightsDet
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Tower

/-!
# Height estimates for the reduction (Report 3, Proposition 3.2)

* A product of `l` elements from a fixed finite list has height `O(l)`.
* `det (1 − C₀ M₁ ⋯ M_l)` for matrices `Mᵢ` from a fixed finite set has height `O(1 + l)`: at each
  place a matrix product is bounded by the product of the entry bounds, with a factor `d` per
  multiplication at the infinite places, and only finitely many places contribute.
* Over a number field the inclusion compares heights with lattice norms (the product formula and
  the logarithmic embedding of `S`-units modulo torsion), and so does any ring map to a number
  field that is injective modulo torsion on `Λ`. Hence `HasHeightSpecializations K` for a number
  field `K` (for a number-field centre, Lemma 3.1 holds with the identity).
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height

variable {k : Type} [Field k] [NumberField k]

/-- The height of a list product is at most the sum of the heights. -/
theorem ReductionHeights.logHeight₁_list_prod_le (l : List k) :
    logHeight₁ l.prod ≤ (l.map logHeight₁).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    linarith [logHeight₁_mul_le a l.prod]

/-- A product of `l` elements of a fixed finite set has height at most `C l`. -/
theorem exists_logHeight₁_list_prod_le (A : Finset k) :
    ∃ C : ℝ, ∀ l : List k, (∀ x ∈ l, x ∈ A) → logHeight₁ l.prod ≤ C * l.length := by
  refine ⟨∑ a ∈ A, logHeight₁ a, fun l hl => ?_⟩
  calc logHeight₁ l.prod ≤ (l.map logHeight₁).sum := ReductionHeights.logHeight₁_list_prod_le l
    _ ≤ (l.map logHeight₁).length • (∑ a ∈ A, logHeight₁ a) := by
        apply List.sum_le_length_nsmul
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact Finset.single_le_sum (f := logHeight₁) (fun i _ => zero_le_logHeight₁ i) (hl y hy)
    _ = (∑ a ∈ A, logHeight₁ a) * l.length := by
        rw [List.length_map, nsmul_eq_mul, mul_comm]

/-- `h(det (1 − C₀ M₁ ⋯ M_l)) ≤ C (1 + l)` for matrices `Mᵢ` from a fixed finite set. -/
theorem exists_logHeight₁_det_one_sub_mul_list_prod_le {d : ℕ}
    (A : Finset (Matrix (Fin d) (Fin d) k)) (C₀ : Matrix (Fin d) (Fin d) k) :
    ∃ C : ℝ, ∀ l : List (Matrix (Fin d) (Fin d) k), (∀ M ∈ l, M ∈ A) →
      logHeight₁ (1 - C₀ * l.prod).det ≤ C * (1 + l.length) :=
  HeightsDet.exists_logHeight₁_det_one_sub_mul_list_prod_le A C₀

/-- A ring map `τ : R → k` to a number field that is injective modulo torsion on `Λ ≤ Rˣ` (only
torsion maps to roots of unity) compares heights with lattice norms on `Λ`. -/
theorem isHeightComparable_of_pow_eq_one {R : Type*} [CommRing R] (τ : R →+* k)
    (Λ : Subgroup Rˣ)
    (hτ : ∀ x : Λ, ∀ n : ℕ, 0 < n → τ ((x : Rˣ) : R) ^ n = 1 → x ∈ CommGroup.torsion Λ) :
    IsHeightComparable τ Λ :=
  HeightsComparable.isHeightComparable_of_pow_eq_one' τ Λ hτ

/-- **Lemma 3.1 for a number-field centre**: over a number field `K` the inclusion of a
subalgebra into its (number) field is a height-comparing specialization. -/
theorem hasHeightSpecializations_of_numberField (K : Type) [Field K] [NumberField K] :
    HasHeightSpecializations K :=
  HeightsComparable.hasHeightSpecializations_of_numberField' K

end BlockCountsUnitEquation
