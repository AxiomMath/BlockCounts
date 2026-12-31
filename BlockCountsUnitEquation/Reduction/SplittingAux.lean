/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Linear-algebra helpers for the diagonalizing splitting (Report 3, Proposition 3.2)

* `aeval_conj_diagonal`: a polynomial evaluated at `P diag(μ) P⁻¹` is `P diag(p(μ)) P⁻¹`.
* `matrix_exists_diagonal_of_aeval_eq_zero`: a matrix annihilated by a separable split polynomial
  is diagonalizable.
* `algebraNorm_pow_eq_algebraNorm_prod`: in a finite Galois extension, conjugate elements (roots
  of one irreducible polynomial) have equal norms, so `N(μ i) ^ n = N(∏ μ)`.
-/

@[expose] public section

namespace BlockCountsUnitEquation.SplittingAux

open Polynomial

/-- A polynomial evaluated at a conjugate of a diagonal matrix. -/
theorem aeval_conj_diagonal {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) E} (hP : IsUnit P.det) (μ : Fin n → E) (p : K[X]) :
    aeval (P * Matrix.diagonal μ * P⁻¹) p =
      P * Matrix.diagonal (fun j => aeval (μ j) p) * P⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, Matrix.mul_add, Matrix.add_mul, ← Matrix.diagonal_add]
  | monomial k a =>
    simp only [aeval_monomial]
    have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have hinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    have hpow : ∀ k : ℕ,
        (P * Matrix.diagonal μ * P⁻¹) ^ k = P * Matrix.diagonal (μ ^ k) * P⁻¹ := by
      intro k
      induction k with
      | zero => simp [hPinv]
      | succ k ih =>
        rw [pow_succ, ih]
        calc P * Matrix.diagonal (μ ^ k) * P⁻¹ * (P * Matrix.diagonal μ * P⁻¹)
            = P * Matrix.diagonal (μ ^ k) * (P⁻¹ * P) * Matrix.diagonal μ * P⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = P * Matrix.diagonal (μ ^ (k + 1)) * P⁻¹ := by
              rw [hinvP, Matrix.mul_one, Matrix.mul_assoc P, Matrix.diagonal_mul_diagonal,
                pow_succ]
              rfl
    rw [hpow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      show (fun j => algebraMap K E a * μ j ^ k) = a • (μ ^ k) from
        funext fun j => by simp [Algebra.smul_def],
      Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- A polynomial annihilating an endomorphism annihilates its restriction to an invariant
submodule. -/
theorem aeval_restrict_eq_zero {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {f : Module.End E V} {W : Submodule E V} (hW : ∀ x ∈ W, f x ∈ W) {p : E[X]}
    (hp : aeval f p = 0) : aeval (f.restrict hW) p = 0 := by
  have hmain : ∀ (r : E[X]) (x : W), (aeval (f.restrict hW) r x : V) = aeval f r x := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ => simp [hr₁, hr₂]
    | monomial k a =>
      intro x
      simp [aeval_monomial, mul_apply_eq_comp, Module.End.pow_restrict _]
  exact LinearMap.ext fun x => Subtype.ext (by simpa [hp] using hmain p x)

/-- An endomorphism of a nontrivial finite-dimensional space annihilated by a nonzero split
polynomial has an eigenvalue. -/
theorem exists_hasEigenvalue_of_aeval_eq_zero {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] [Nontrivial V] [FiniteDimensional E V] {f : Module.End E V} {p : E[X]}
    (hsplit : p.Splits) (hp0 : p ≠ 0) (hfp : aeval f p = 0) : ∃ c, f.HasEigenvalue c := by
  have hint : IsIntegral E f := IsIntegral.of_finite E f
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero
    ((hsplit.of_dvd hp0 (minpoly.dvd E f hfp)).roots_ne_zero (minpoly.natDegree_pos hint).ne')
  exact ⟨c, Module.End.hasEigenvalue_of_isRoot (mem_roots'.mp hc).2⟩

/-- The eigenspaces of an endomorphism annihilated by a separable split polynomial span the
whole space. -/
theorem iSup_eigenspace_eq_top_of_aeval_eq_zero {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {f : Module.End E V} {p : E[X]} (hsep : p.Separable)
    (hsplit : p.Splits) (hfp : aeval f p = 0) : ⨆ μ, f.eigenspace μ = ⊤ := by
  set W : Submodule E V := ⨆ μ, f.eigenspace μ with hW
  have hWinvt : W ∈ f.invtSubmodule := by
    rw [hW, Module.End.mem_invtSubmodule, ← Submodule.map_le_iff_le_comap, Submodule.map_iSup]
    apply iSup_le
    intro μ
    apply Submodule.map_le_iff_le_comap.mpr
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem μ ?_
    rw [Module.End.mem_eigenspace_iff, hx, map_smul, hx]
  obtain ⟨W', hW'invt, hcompl⟩ := Module.End.isSemisimple_iff.mp
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hfp) W hWinvt
  have hpres : ∀ x ∈ W', f x ∈ W' := (Module.End.mem_invtSubmodule (f := f)).mp hW'invt
  have hW'bot : W' = ⊥ := by
    by_contra hne
    have : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨c, hc⟩ := exists_hasEigenvalue_of_aeval_eq_zero hsplit hsep.ne_zero
      (aeval_restrict_eq_zero hpres hfp)
    obtain ⟨v, hveb, hvne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hc)
    have hvc : f v = c • (v : V) := by
      simpa [LinearMap.restrict_apply] using
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hveb)
    have hmem : (v : V) ∈ W ⊓ W' :=
      ⟨Submodule.mem_iSup_of_mem c (Module.End.mem_eigenspace_iff.mpr hvc), v.2⟩
    rw [hcompl.inf_eq_bot] at hmem
    exact hvne (Subtype.ext (by simpa using hmem))
  have hsup : W ⊔ W' = ⊤ := hcompl.sup_eq_top
  rwa [hW'bot, sup_bot_eq] at hsup

/-- A matrix annihilated by a separable split polynomial is diagonalizable. -/
theorem matrix_exists_diagonal_of_aeval_eq_zero {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (p : E[X]) (hsep : p.Separable) (hsplit : p.Splits)
    (hM : aeval M p = 0) :
    ∃ (P : Matrix (Fin n) (Fin n) E) (μ : Fin n → E),
      IsUnit P.det ∧ M = P * Matrix.diagonal μ * P⁻¹ := by
  classical
  set f : Module.End E (Fin n → E) := Matrix.toLin' M with hf
  have hfp : aeval f p = 0 := by
    rw [hf, ← show Matrix.toLinAlgEquiv' (R := E) (n := Fin n) M = Matrix.toLin' M from rfl,
      Polynomial.aeval_algHom_apply, hM, map_zero]
  have hinternal : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep f) (iSup_eigenspace_eq_top_of_aeval_eq_zero hsep hsplit hfp)
  let v : (μ : E) → Module.Basis (Module.Basis.ofVectorSpaceIndex E (f.eigenspace μ)) E
      (f.eigenspace μ) := fun μ => Module.Basis.ofVectorSpace E (f.eigenspace μ)
  let b' := hinternal.collectedBasis v
  have hb' : ∀ a, f (b' a) = a.1 • b' a := fun a =>
    Module.End.mem_eigenspace_iff.mp (hinternal.collectedBasis_mem v a)
  have : Fintype (Σ μ : E, Module.Basis.ofVectorSpaceIndex E (f.eigenspace μ)) :=
    FiniteDimensional.fintypeBasisIndex b'
  have hcard : Fintype.card (Σ μ : E, Module.Basis.ofVectorSpaceIndex E (f.eigenspace μ)) = n := by
    rw [← Module.finrank_eq_card_basis b', Module.finrank_pi, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let b := b'.reindex e
  set μfun : Fin n → E := fun i => (e.symm i).1 with hμfun
  have hbval : ∀ i, b i = b' (e.symm i) := fun i => by simp [b, Module.Basis.reindex_apply]
  have hbeig : ∀ i, f (b i) = μfun i • b i := fun i => by rw [hbval i, hb' (e.symm i)]
  have hdiag : LinearMap.toMatrix b b f = Matrix.diagonal μfun := by
    ext i j
    rw [LinearMap.toMatrix_apply, hbeig j, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    obtain rfl | h := eq_or_ne i j
    · simp
    · simp [Finsupp.single_eq_of_ne, h]
  set e0 := Pi.basisFun E (Fin n) with he0
  set P := e0.toMatrix b with hP
  have hdet : IsUnit P.det := by
    have : Invertible P := Module.Basis.invertibleToMatrix e0 b
    exact (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_invertible P)
  refine ⟨P, μfun, hdet, ?_⟩
  have hMeq : M = LinearMap.toMatrix e0 e0 f := by
    rw [hf, show (LinearMap.toMatrix e0 e0) = LinearMap.toMatrix' from rfl]
    exact (LinearMap.toMatrix'_toLin' M).symm
  have hPinv : P⁻¹ = b.toMatrix e0 :=
    Matrix.inv_eq_left_inv (Module.Basis.toMatrix_mul_toMatrix_flip b e0)
  rw [hMeq, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix e0 b e0 b f, hdiag, hPinv]

/-- Roots of one irreducible polynomial in a finite Galois extension have equal norms. -/
theorem algebraNorm_pow_eq_algebraNorm_prod {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] {n : ℕ} (m : K[X]) (hm : Irreducible m)
    (μ : Fin n → E) (hμ : ∀ j, aeval (μ j) m = 0) (i : Fin n) :
    Algebra.norm K (μ i) ^ n = Algebra.norm K (∏ j, μ j) := by
  have hmin : ∀ j, minpoly K (μ j) = m * C (leadingCoeff m)⁻¹ := fun j =>
    (minpoly.eq_of_irreducible hm (hμ j)).symm
  have hnorm : ∀ j, Algebra.norm K (μ j) = Algebra.norm K (μ i) := by
    intro j
    have hconj : IsConjRoot K (μ i) (μ j) := by rw [isConjRoot_def, hmin i, hmin j]
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_orbitRel.mp hconj
    rw [← show σ (μ j) = μ i from hσ, Algebra.norm_eq_of_algEquiv σ]
  calc Algebra.norm K (μ i) ^ n = ∏ _j : Fin n, Algebra.norm K (μ i) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∏ j : Fin n, Algebra.norm K (μ j) := Finset.prod_congr rfl fun j _ => (hnorm j).symm
    _ = Algebra.norm K (∏ j, μ j) := by rw [map_prod]

end BlockCountsUnitEquation.SplittingAux
