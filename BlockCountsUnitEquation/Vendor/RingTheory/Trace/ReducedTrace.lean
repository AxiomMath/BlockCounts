/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AxiomProver, Axiom Math
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import StacksCore.Algebra.Split.CentralSimple
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Reduced trace of a central simple algebra

The reduced trace is computed from a finite Galois splitting. The result is independent
of the splitting and of the splitting field.

## Provenance

Vendored from Axiom Math's internal Lean library (commit 2b2074d),
`Math/RingTheory/Trace/ReducedTrace.lean`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Algebra.IsCentralSimple

variable {F D : Type*} [Field F] [Ring D] [Algebra F D]

open Polynomial Matrix

section MatrixAut

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Skolem–Noether for matrix algebras**: every `K`-algebra automorphism of `M_n(K)` is
conjugation by an invertible matrix. -/
theorem exists_units_conj_of_algEquiv (σ : Matrix n n K ≃ₐ[K] Matrix n n K) :
    ∃ P : (Matrix n n K)ˣ, ∀ A,
      σ A = (P : Matrix n n K) * A * ((P⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) := by
  set f : Module.End K (n → K) ≃ₐ[K] Module.End K (n → K) :=
    (Matrix.toLinAlgEquiv'.symm.trans σ).trans Matrix.toLinAlgEquiv'
  obtain ⟨T, hT⟩ := f.eq_linearEquivConjAlgEquiv
  refine ⟨⟨LinearMap.toMatrix' (T : (n → K) →ₗ[K] n → K),
    LinearMap.toMatrix' (T.symm : (n → K) →ₗ[K] n → K), ?_, ?_⟩, fun A => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · have h := congrArg (fun g => g (Matrix.toLin' A)) hT
    simp only [f, AlgEquiv.trans_apply, LinearEquiv.conjAlgEquiv_apply] at h
    have hA : Matrix.toLinAlgEquiv'.symm (Matrix.toLin' A) = A :=
      AlgEquiv.symm_apply_apply Matrix.toLinAlgEquiv' A
    rw [hA] at h
    have h' : σ A = LinearMap.toMatrix'
        ((T : (n → K) →ₗ[K] n → K) ∘ₗ Matrix.toLin' A ∘ₗ (T.symm : (n → K) →ₗ[K] n → K)) := by
      rw [← h]
      exact (LinearMap.toMatrix'_toLin' _).symm
    change _ = LinearMap.toMatrix' (T : (n → K) →ₗ[K] n → K) * A *
      LinearMap.toMatrix' (T.symm : (n → K) →ₗ[K] n → K)
    rw [h', LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      Matrix.mul_assoc]

/-- The characteristic polynomial is invariant under `K`-algebra automorphisms of `M_n(K)`. -/
theorem charpoly_algEquiv (σ : Matrix n n K ≃ₐ[K] Matrix n n K) (A : Matrix n n K) :
    (σ A).charpoly = A.charpoly := by
  obtain ⟨P, hP⟩ := exists_units_conj_of_algEquiv σ
  rw [hP, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj P A

end MatrixAut

section Splitting

variable {L : Type*} [Field L] [Algebra F L] {n : ℕ}

/-- The `F`-algebra map `D → M_n(L)`, `d ↦ s(1 ⊗ d)`, of a splitting `s`. -/
def splitHom (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) : D →ₐ[F] Matrix (Fin n) (Fin n) L :=
  ((s : L ⊗[F] D →ₐ[L] Matrix (Fin n) (Fin n) L).restrictScalars F).comp
    Algebra.TensorProduct.includeRight

theorem splitHom_apply (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    splitHom s d = s (1 ⊗ₜ d) :=
  rfl

/-- The characteristic polynomial `charpoly(s(1 ⊗ d)) ∈ L[X]` for a splitting `s`. -/
def charpolySplit (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) : L[X] :=
  (splitHom s d).charpoly

/-- **Independence of the splitting**: two splittings of `D` over `L` give the same
characteristic polynomial (Skolem–Noether for `M_n(L)`). -/
theorem charpolySplit_eq (s s' : (L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)) (d : D) :
    charpolySplit s d = charpolySplit s' d := by
  have h : s' (1 ⊗ₜ d) = (s.symm.trans s') (s (1 ⊗ₜ d)) := by simp
  rw [charpolySplit, charpolySplit, splitHom_apply, splitHom_apply, h, charpoly_algEquiv]

theorem charpolySplit_monic (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (d : D) : (charpolySplit s d).Monic :=
  Matrix.charpoly_monic _

theorem charpolySplit_natDegree (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    (charpolySplit s d).natDegree = n := by
  rw [charpolySplit, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The twist of a splitting by `τ ∈ Aut(L/F)`: `x ↦ τ(s((τ⁻¹ ⊗ id) x))`. -/
def twistSplitting (τ : L ≃ₐ[F] L)
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L :=
  AlgEquiv.ofRingEquiv (f := ((Algebra.TensorProduct.congr τ.symm AlgEquiv.refl).trans
    ((s.restrictScalars F).trans (AlgEquiv.mapMatrix τ))).toRingEquiv) (fun c => by
    have h1 : (Algebra.TensorProduct.congr τ.symm (AlgEquiv.refl : D ≃ₐ[F] D))
        (algebraMap L (L ⊗[F] D) c) = algebraMap L (L ⊗[F] D) (τ.symm c) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    change AlgEquiv.mapMatrix τ (s ((Algebra.TensorProduct.congr τ.symm
      (AlgEquiv.refl : D ≃ₐ[F] D)) (algebraMap L (L ⊗[F] D) c))) = _
    rw [h1, AlgEquiv.commutes]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp)

theorem twistSplitting_one_tmul (τ : L ≃ₐ[F] L)
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    twistSplitting τ s (1 ⊗ₜ d) = (s (1 ⊗ₜ d)).map τ := by
  simp [twistSplitting]

theorem charpolySplit_twistSplitting (τ : L ≃ₐ[F] L)
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    charpolySplit (twistSplitting τ s) d = (charpolySplit s d).map (τ : L →+* L) := by
  rw [charpolySplit, splitHom_apply, twistSplitting_one_tmul, charpolySplit, splitHom_apply]
  exact Matrix.charpoly_map _ (τ : L →+* L)

/-- **Rationality**: for a finite Galois splitting field `L`, the coefficients of
`charpoly(s(1 ⊗ d))` lie in `F`. -/
theorem charpolySplit_mem_lifts [FiniteDimensional F L] [IsGalois F L]
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (d : D) : charpolySplit s d ∈ Polynomial.lifts (algebraMap F L) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro k
  rw [← IntermediateField.mem_bot, IsGalois.mem_bot_iff_fixed]
  intro τ
  have h := charpolySplit_eq (twistSplitting τ s) s d
  rw [charpolySplit_twistSplitting] at h
  have := congrArg (fun p : L[X] => p.coeff k) h
  simpa [Polynomial.coeff_map] using this

variable [FiniteDimensional F L] [IsGalois F L]

theorem exists_charpolyRed (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    ∃ q : F[X], q.map (algebraMap F L) = charpolySplit s d ∧ q.natDegree = n ∧ q.Monic := by
  obtain ⟨q, hq, hdeg, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (charpolySplit_mem_lifts s d) (charpolySplit_monic s d)
  exact ⟨q, hq, hdeg.trans (charpolySplit_natDegree s d), hm⟩

/-- **The reduced characteristic polynomial** `charpoly_red(d) ∈ F[X]` of `d ∈ D`, computed from
a splitting over a finite Galois extension `L / F`. -/
def charpolyRed (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) : F[X] :=
  (exists_charpolyRed s d).choose

theorem map_charpolyRed (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    (charpolyRed s d).map (algebraMap F L) = charpolySplit s d :=
  (exists_charpolyRed s d).choose_spec.1

theorem charpolyRed_natDegree (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    (charpolyRed s d).natDegree = n :=
  (exists_charpolyRed s d).choose_spec.2.1

theorem charpolyRed_monic (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    (charpolyRed s d).Monic :=
  (exists_charpolyRed s d).choose_spec.2.2

/-- `charpoly_red` is characterized by its image in `L[X]`. -/
theorem charpolyRed_eq_of_map (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) {q : F[X]}
    (hq : q.map (algebraMap F L) = charpolySplit s d) : charpolyRed s d = q :=
  Polynomial.map_injective _ (algebraMap F L).injective ((map_charpolyRed s d).trans hq.symm)

/-- **`charpoly_red` is independent of the splitting.** -/
theorem charpolyRed_eq (s s' : (L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)) (d : D) :
    charpolyRed s d = charpolyRed s' d :=
  charpolyRed_eq_of_map s d ((map_charpolyRed s' d).trans (charpolySplit_eq s' s d))

/-- **The reduced trace** `Trd(d) = -[X^{n-1}] charpoly_red(d)`, so that
`Trd(d) = tr s(1 ⊗ d)`. -/
def reducedTrace (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) : F :=
  -(charpolyRed s d).coeff (n - 1)

theorem algebraMap_reducedTrace [NeZero n] (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    algebraMap F L (reducedTrace s d) = (splitHom s d).trace := by
  rw [reducedTrace, map_neg, ← Polynomial.coeff_map, map_charpolyRed,
    Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
  rfl

theorem reducedTrace_eq (s s' : (L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)) (d : D) :
    reducedTrace s d = reducedTrace s' d := by
  rw [reducedTrace, reducedTrace, charpolyRed_eq s s']

/-- **`Trd : D →ₗ[F] F`** is `F`-linear. -/
def reducedTraceLinearMap [NeZero n]
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) : D →ₗ[F] F where
  toFun := reducedTrace s
  map_add' a b := (algebraMap F L).injective (by
    rw [map_add, algebraMap_reducedTrace, algebraMap_reducedTrace, algebraMap_reducedTrace,
      map_add, Matrix.trace_add])
  map_smul' c a := (algebraMap F L).injective (by
    rw [RingHom.id_apply, smul_eq_mul, map_mul, algebraMap_reducedTrace, algebraMap_reducedTrace,
      map_smul, Matrix.trace_smul, Algebra.smul_def])

end Splitting

section BaseChange

variable {L E : Type*} [Field L] [Field E] [Algebra F L] [Algebra F E]
  [Algebra L E] [IsScalarTower F L E] {n : ℕ}

/-- Scalar extension of a splitting of an algebra. -/
def baseChangeSplitting (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    E ⊗[F] D ≃ₐ[E] Matrix (Fin n) (Fin n) E :=
  (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid L E E).symm AlgEquiv.refl).trans <|
    (Algebra.TensorProduct.assoc F L E E L D).trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl s).trans <|
    (matrixEquivTensorL L E (Fin n) E).symm

/-- Scalar extension applies the field embedding entry by entry to the matrix of `d`. -/
theorem baseChangeSplitting_one_tmul (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    baseChangeSplitting (E := E) s (1 ⊗ₜ[F] d) =
      (s (1 ⊗ₜ[F] d)).map (algebraMap L E) := by
  simp [baseChangeSplitting, matrixEquivTensorL, matrixEquivTensor_apply_symm]

/-- Scalar extension maps the coefficients of the characteristic polynomial. -/
theorem charpolySplit_baseChangeSplitting (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (d : D) :
    charpolySplit (baseChangeSplitting (E := E) s) d =
      (charpolySplit s d).map (algebraMap L E) := by
  simp only [charpolySplit, splitHom_apply, baseChangeSplitting_one_tmul]
  exact Matrix.charpoly_map _ _

end BaseChange

section Independence

variable {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
variable {L' : Type*} [Field L'] [Algebra F L'] [FiniteDimensional F L'] [IsGalois F L']
variable {n : ℕ}

/-- **Independence of the splitting field**: splittings over two finite Galois extensions which
embed in a common field `Ω` define the same reduced characteristic polynomial. -/
theorem charpolyRed_eq_of_algHom {Ω : Type*} [Field Ω] [Algebra F Ω] (ι : L →ₐ[F] Ω)
    (ι' : L' →ₐ[F] Ω) (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (s' : L' ⊗[F] D ≃ₐ[L'] Matrix (Fin n) (Fin n) L') (d : D) :
    charpolyRed s d = charpolyRed s' d := by
  let : Algebra L Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let : Algebra L' Ω := ι'.toRingHom.toAlgebra
  have : IsScalarTower F L' Ω := IsScalarTower.of_algebraMap_eq fun x => (ι'.commutes x).symm
  have h1 : (charpolyRed s d).map (algebraMap F Ω) =
      charpolySplit (baseChangeSplitting (E := Ω) s) d := by
    rw [charpolySplit_baseChangeSplitting, ← map_charpolyRed s d, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  have h2 : (charpolyRed s' d).map (algebraMap F Ω) =
      charpolySplit (baseChangeSplitting (E := Ω) s') d := by
    rw [charpolySplit_baseChangeSplitting, ← map_charpolyRed s' d, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  exact Polynomial.map_injective _ (algebraMap F Ω).injective
    (h1.trans ((charpolySplit_eq _ _ d).trans h2.symm))

/-- Splittings over any two finite Galois extensions define the same reduced characteristic
polynomial. -/
theorem charpolyRed_eq_charpolyRed
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (s' : L' ⊗[F] D ≃ₐ[L'] Matrix (Fin n) (Fin n) L') (d : D) :
    charpolyRed s d = charpolyRed s' d :=
  charpolyRed_eq_of_algHom (IsAlgClosed.lift (M := AlgebraicClosure F))
    (IsAlgClosed.lift (M := AlgebraicClosure F)) s s' d

end Independence

section Choice

variable (F D) [FiniteDimensional F D] [Algebra.IsCentral F D] [IsSimpleRing D]

/-- A finite Galois splitting of the canonical degree over a subfield of the algebraic closure. -/
theorem exists_galoisSplitting :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      Nonempty (L ⊗[F] D ≃ₐ[L] Matrix (Fin (degree F D)) (Fin (degree F D)) L) := by
  obtain ⟨L, hfin, hgal, n, _, ⟨s⟩⟩ :=
    exists_finite_galois_split (k := F) (A := D) (k_bar := AlgebraicClosure F)
  obtain rfl := IsSplit.matrix_size_eq_degree L s
  exact ⟨L, hfin, hgal, ⟨s⟩⟩

/-- A chosen finite Galois splitting field inside the algebraic closure of the base field. -/
def galoisSplittingField : IntermediateField F (AlgebraicClosure F) :=
  (exists_galoisSplitting F D).choose

instance instFiniteDimensionalGaloisSplittingField :
    FiniteDimensional F (galoisSplittingField F D) :=
  (exists_galoisSplitting F D).choose_spec.1

instance instIsGaloisGaloisSplittingField : IsGalois F (galoisSplittingField F D) :=
  (exists_galoisSplitting F D).choose_spec.2.1

/-- A splitting over the chosen finite Galois splitting field. -/
def galoisSplitting :
    galoisSplittingField F D ⊗[F] D ≃ₐ[galoisSplittingField F D]
      Matrix (Fin (degree F D)) (Fin (degree F D)) (galoisSplittingField F D) :=
  (exists_galoisSplitting F D).choose_spec.2.2.some


/-- The reduced trace `Trd : D →ₗ[F] F` of a finite-dimensional central simple algebra. -/
def reducedTraceOf : D →ₗ[F] F :=
  reducedTraceLinearMap (galoisSplitting F D)

variable {F D}

/-- Every finite Galois splitting computes the reduced trace of the algebra. -/
theorem reducedTrace_eq_reducedTraceOf {L : Type*} [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] {n : ℕ}
    (s : L ⊗[F] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (d : D) :
    reducedTrace s d = reducedTraceOf F D d := by
  obtain rfl := IsSplit.matrix_size_eq_degree L s
  change reducedTrace s d = reducedTrace (galoisSplitting F D) d
  rw [reducedTrace, reducedTrace, charpolyRed_eq_charpolyRed s (galoisSplitting F D)]

end Choice

end Algebra.IsCentralSimple
