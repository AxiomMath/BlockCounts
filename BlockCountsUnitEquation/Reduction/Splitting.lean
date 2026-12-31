/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.ReducedNorm.Expanding
public import BlockCountsUnitEquation.Reduction.SplittingAux
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Basic

/-!
# A Galois splitting field diagonalizing the letters (Report 3, Proposition 3.2, first paragraph)

There is a finite Galois extension `E/K` and a `K`-algebra map `ρ : D → M_d(E)` computing the
reduced norm (`Nrd(z) = det ρ(z)`) in which every letter is diagonalizable: `K[s]` is a field, so
the minimal polynomial of `s` is irreducible and separable (characteristic zero), and `E` may be
enlarged to contain all eigenvalues. Each eigenvalue `μ` of a letter `s` satisfies
`N_{E/K}(μ) ^ d = Nrd(s) ^ {[E : K]}` (3.4): the reduced characteristic polynomial is a power of
the minimal polynomial, so the `d` eigenvalues form one Galois orbit with equal multiplicities.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Algebra.IsCentralSimple Matrix Module SplittingAux

variable (K D : Type) [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- A finite Galois splitting `ρ : D →ₐ[K] M_d(E)` computing `Nrd` that diagonalizes every element
of a finite set `A`. -/
theorem exists_splitting_diagonalization (A : Finset D) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (ρ : D →ₐ[K] Matrix (Fin (degree K D)) (Fin (degree K D)) E),
      (∀ z, algebraMap K E (reducedNormOf K D z) = (ρ z).det) ∧
      ∀ s ∈ A, ∃ (P : Matrix (Fin (degree K D)) (Fin (degree K D)) E) (μ : Fin (degree K D) → E),
        IsUnit P.det ∧ ρ s = P * diagonal μ * P⁻¹ := by
  classical
  set Ω := AlgebraicClosure K
  set L₀ := galoisSplittingField K D
  set q : Polynomial K := ∏ s ∈ A, minpoly K s
  set F : IntermediateField K Ω := IntermediateField.adjoin K (q.rootSet Ω)
  have hqΩ : (q.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have : q.IsSplittingField K F := IntermediateField.adjoin_rootSet_isSplittingField hqΩ
  have : Normal K F := Normal.of_isSplittingField q
  have : FiniteDimensional K F := Polynomial.IsSplittingField.finiteDimensional F q
  let E : IntermediateField K Ω := L₀ ⊔ F
  have : IsGalois K E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hle : L₀ ≤ E := le_sup_left
  let ρ : D →ₐ[K] Matrix (Fin (degree K D)) (Fin (degree K D)) E :=
    (IntermediateField.inclusion hle).mapMatrix.comp (splitHom (galoisSplitting K D))
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_⟩
  · intro z
    have h1 := algebraMap_reducedNorm (galoisSplitting K D) z
    rw [reducedNorm_eq_reducedNormOf] at h1
    simp only [ρ, AlgHom.comp_apply]
    rw [← AlgHom.map_det, ← h1]
    exact ((IntermediateField.inclusion hle).commutes _).symm
  · intro s hs
    have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ =>
      minpoly.ne_zero (Algebra.IsIntegral.isIntegral t)
    have hsplit : ((minpoly K s).map (algebraMap K E)).Splits := by
      apply IntermediateField.splits_of_splits (IsAlgClosed.splits _)
      intro x hx
      apply (le_sup_right : F ≤ E)
      apply IntermediateField.subset_adjoin
      rw [Polynomial.mem_rootSet] at hx ⊢
      refine ⟨hq0, ?_⟩
      rw [map_prod]
      exact Finset.prod_eq_zero hs hx.2
    have hsep : ((minpoly K s).map (algebraMap K E)).Separable :=
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral s)).separable.map
    refine matrix_exists_diagonal_of_aeval_eq_zero (ρ s) _ hsep hsplit ?_
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

variable {K D}

/-- **(3.4).** In a splitting `ρ` computing `Nrd`, if `ρ s = P diag(μ) P⁻¹`, then
`N_{E/K}(μ i) ^ d = Nrd(s) ^ {[E : K]}` for every `i`. -/
theorem algebraNorm_pow_degree_eq {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (ρ : D →ₐ[K] Matrix (Fin (degree K D)) (Fin (degree K D)) E)
    (hρ : ∀ z, algebraMap K E (reducedNormOf K D z) = (ρ z).det) {s : D}
    {P : Matrix (Fin (degree K D)) (Fin (degree K D)) E} {μ : Fin (degree K D) → E}
    (hP : IsUnit P.det) (hdiag : ρ s = P * diagonal μ * P⁻¹) (i : Fin (degree K D)) :
    Algebra.norm K (μ i) ^ degree K D = reducedNormOf K D s ^ finrank K E := by
  have hroot : ∀ j, Polynomial.aeval (μ j) (minpoly K s) = 0 := by
    intro j
    have h0 : Polynomial.aeval (ρ s) (minpoly K s) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [hdiag, aeval_conj_diagonal hP] at h0
    have h1 := congrArg (fun A => P⁻¹ * A * P) h0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [show P⁻¹ * (P * diagonal (fun j => Polynomial.aeval (μ j) (minpoly K s)) * P⁻¹) * P
        = (P⁻¹ * P) * diagonal (fun j => Polynomial.aeval (μ j) (minpoly K s)) * (P⁻¹ * P) by
          simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul P hP, Matrix.one_mul,
          Matrix.mul_one] at h1
    simpa using congrFun (congrFun h1 j) j
  rw [algebraNorm_pow_eq_algebraNorm_prod (minpoly K s)
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral s)) μ hroot i]
  have hdet : algebraMap K E (reducedNormOf K D s) = ∏ j, μ j := by
    rw [hρ, hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv,
      mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ hP, one_mul]
  rw [← hdet, Algebra.norm_algebraMap]

end BlockCountsUnitEquation
