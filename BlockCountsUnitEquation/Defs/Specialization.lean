/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.FiniteType

/-!
# Specializations that compare heights with lattice norms

Report 3 writes `[x]` for the vector of `x ∈ Λ` in fixed lattice coordinates on `Λ` modulo
torsion, and Lemma 3.1 produces a map `τ` to a number field with `h(τ x) ≍ ‖[x]‖₁` on `Λ`.
Lattice coordinates are a homomorphism `φ : Λ →* ℤ^b` (written multiplicatively) with kernel the
torsion subgroup; the comparison is asked for every such `φ` (any two are comparable).

`HasHeightSpecializations K` says that this is available for every finitely generated
`ℚ`-subalgebra of every finite extension of `K`: over a number field it holds with `τ` the
inclusion; over any field of characteristic zero it is Lemma 3.1, from Hilbert
irreducibility.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height

/-- `τ : R → k` compares heights with lattice norms on `Λ ≤ Rˣ`: for all lattice coordinates
`φ` on `Λ` modulo torsion there is `C > 0` with `h(τ x) ≤ C ‖φ x‖₁` and `‖φ x‖₁ ≤ C h(τ x)`. -/
def IsHeightComparable {R k : Type*} [CommRing R] [Field k] [NumberField k] (τ : R →+* k)
    (Λ : Subgroup Rˣ) : Prop :=
  ∀ (b : ℕ) (φ : Λ →* Multiplicative (Fin b → ℤ)), φ.ker = CommGroup.torsion Λ →
    ∃ C : ℝ, 0 < C ∧ ∀ x : Λ,
      logHeight₁ (τ ((x : Rˣ) : R)) ≤ C * ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ∧
      ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ≤ C * logHeight₁ (τ ((x : Rˣ) : R))

/-- Every finitely generated subgroup of the units of every finitely generated `ℚ`-subalgebra of
every finite extension `E` of `K` has a height-comparing specialization to a number field. -/
def HasHeightSpecializations (K : Type) [Field K] : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E]
    (R : Subalgebra ℚ E), R.FG → ∀ Λ : Subgroup Rˣ, Λ.FG →
      ∃ (k : Type) (_ : Field k) (_ : NumberField k) (τ : R →+* k), IsHeightComparable τ Λ

end BlockCountsUnitEquation
