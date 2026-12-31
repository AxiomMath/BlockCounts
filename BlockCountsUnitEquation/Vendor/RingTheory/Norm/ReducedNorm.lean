/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AxiomProver, Axiom Math
-/
module

public import BlockCountsUnitEquation.Vendor.RingTheory.Trace.ReducedTrace
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Reduced norm of a central simple algebra

The reduced norm is the signed constant coefficient of the reduced characteristic polynomial.
Over a splitting field it is the determinant of the split matrix. In particular it defines a
multiplicative homomorphism `D →* F`, and its `degree F D`-th power is the algebra norm.

## Provenance

Vendored from Axiom Math's internal Lean library (commit 2b2074d),
`Math/RingTheory/Norm/ReducedNorm.lean`.
-/

@[expose] public noncomputable section

open Polynomial Matrix
open scoped TensorProduct

namespace Algebra.IsCentralSimple

section Splitting

variable {F D L : Type*} [Field F] [Ring D] [Algebra F D] [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L] {n : ℕ}

/-- **The reduced norm** `Nrd(d) = (-1)^n charpoly_red(d)(0)`, so that `Nrd(d) = det s(1 ⊗ d)`. -/
def reducedNorm (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) : F :=
  (-1) ^ n * (charpolyRed s d).coeff 0

/-- `Nrd(d)` maps to `det s(1 ⊗ d)`. -/
theorem algebraMap_reducedNorm (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    algebraMap F L (reducedNorm s d) = (splitHom s d).det := by
  rw [reducedNorm, map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map, map_charpolyRed,
    Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  rfl

theorem reducedNorm_eq (s s' : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    reducedNorm s d = reducedNorm s' d := by
  rw [reducedNorm, reducedNorm, charpolyRed_eq s s']

/-- **`Nrd` is multiplicative.** -/
theorem reducedNorm_mul (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a b : D) :
    reducedNorm s (a * b) = reducedNorm s a * reducedNorm s b := by
  apply (algebraMap F L).injective
  rw [map_mul, algebraMap_reducedNorm, algebraMap_reducedNorm, algebraMap_reducedNorm, map_mul,
    Matrix.det_mul]

theorem reducedNorm_one (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) : reducedNorm s 1 = 1 := by
  apply (algebraMap F L).injective
  rw [algebraMap_reducedNorm, map_one, map_one, Matrix.det_one]

/-- `Nrd : D →* F`. -/
def reducedNormHom (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) : D →* F where
  toFun := reducedNorm s
  map_one' := reducedNorm_one s
  map_mul' := reducedNorm_mul s

theorem reducedNorm_algebraMap (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : F) :
    reducedNorm s (algebraMap F D a) = a ^ n := by
  apply (algebraMap F L).injective
  rw [algebraMap_reducedNorm, AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
  simp only [Pi.algebraMap_apply]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]

theorem reducedNorm_zero (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) [NeZero n] :
    reducedNorm s 0 = 0 := by
  have := reducedNorm_algebraMap s (0 : F)
  rwa [map_zero, zero_pow (NeZero.ne n)] at this

end Splitting

section NormMatrix

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]

/-- The `K`-linear equivalence `M_m(K) ≃ (K^m)^m` sending a matrix to its columns. -/
private def columnsEquiv : Matrix m m K ≃ₗ[K] (m → m → K) :=
  (Matrix.transposeLinearEquiv m m K K).trans (Matrix.ofLinearEquiv K).symm

/-- **The norm of `M_m(K)` over `K`** is `det^m`. -/
private theorem norm_matrix (A : Matrix m m K) :
    Algebra.norm K A = A.det ^ Fintype.card m := by
  rw [Algebra.norm_apply, ← LinearMap.det_conj _ (columnsEquiv (K := K) (m := m))]
  have h : (columnsEquiv (K := K) (m := m) : Matrix m m K →ₗ[K] m → m → K) ∘ₗ
      Algebra.lmul K (Matrix m m K) A ∘ₗ
        ((columnsEquiv (K := K) (m := m)).symm : (m → m → K) →ₗ[K] Matrix m m K) =
      LinearMap.pi fun j => Matrix.toLin' A ∘ₗ LinearMap.proj j := by
    ext v j i
    simp [columnsEquiv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      mul_comm]
  rw [h, LinearMap.det_pi]
  simp [LinearMap.det_toLin']

end NormMatrix

section NormCompare

variable {F : Type*} [Field F] {D : Type*} [Ring D] [Algebra F D] [FiniteDimensional F D]
variable {L : Type*} [Field L] [Algebra F L] {n : ℕ}

omit [FiniteDimensional F D] in
private theorem lmul_one_tmul (d : D) :
    Algebra.lmul L (L ⊗[F] D) (1 ⊗ₜ d) =
      LinearMap.baseChange L (Algebra.lmul F D d) := by
  ext x
  simp

/-- `N_{L ⊗ D / L}(1 ⊗ d) = N_{D/F}(d)`. -/
private theorem norm_one_tmul (d : D) :
    Algebra.norm L ((1 : L) ⊗ₜ[F] d) = algebraMap F L (Algebra.norm F d) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, lmul_one_tmul, LinearMap.det_baseChange]

variable [FiniteDimensional F L] [IsGalois F L]

/-- **`Nrd(d)^n = N_{D/F}(d)`**: the `n`-th power of the reduced norm is the algebra norm. -/
theorem reducedNorm_pow (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    reducedNorm s d ^ n = Algebra.norm F d := by
  apply (algebraMap F L).injective
  rw [map_pow, algebraMap_reducedNorm, ← norm_one_tmul, ← Algebra.norm_eq_of_algEquiv s,
    norm_matrix, Fintype.card_fin]
  rfl

end NormCompare

section Choice

variable {F D : Type*} [Field F] [Ring D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [IsSimpleRing D]

variable (F D) in
/-- The reduced norm `Nrd : D →* F` of a finite-dimensional central simple algebra. -/
def reducedNormOf : D →* F :=
  reducedNormHom (galoisSplitting F D)

/-- Every finite Galois splitting computes the reduced norm. -/
theorem reducedNorm_eq_reducedNormOf {L : Type*} [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] {n : ℕ}
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    reducedNorm s d = reducedNormOf F D d := by
  obtain rfl := IsSplit.matrix_size_eq_degree L s
  change reducedNorm s d = reducedNorm (galoisSplitting F D) d
  rw [reducedNorm, reducedNorm, charpolyRed_eq_charpolyRed s (galoisSplitting F D)]

variable (F D)

/-- `Nrd(d)^n = N_{D/F}(d)` for `n = degree F D`. -/
theorem reducedNormOf_pow (d : D) :
    reducedNormOf F D d ^ degree F D = Algebra.norm F d :=
  reducedNorm_pow _ d

@[simp] theorem reducedNormOf_algebraMap (a : F) :
    reducedNormOf F D (algebraMap F D a) = a ^ degree F D :=
  reducedNorm_algebraMap _ a

end Choice

/-- On a commutative central field extension the reduced norm is the field norm. -/
theorem reducedNormOf_eq_norm_of_field (F D : Type*) [Field F] [Field D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (d : D) :
    reducedNormOf F D d = Algebra.norm F d := by
  have hsurj : Function.Surjective (algebraMap F D) := fun x => by
    have hx : x ∈ Subalgebra.center F D := by
      rw [Subalgebra.mem_center_iff]
      exact fun y => mul_comm y x
    rwa [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hx
  have hfin : Module.finrank F D = 1 :=
    Module.finrank_of_bijective_algebraMap ⟨(algebraMap F D).injective, hsurj⟩
  simpa [degree, hfin] using reducedNormOf_pow F D d

end Algebra.IsCentralSimple
