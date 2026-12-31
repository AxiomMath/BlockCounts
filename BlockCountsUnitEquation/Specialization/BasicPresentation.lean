/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Specializing a finite extension of `ℚ(t₁, …, t_m)` at a rational point

Write `A = ℚ[t₁, …, t_m]` and `F = Frac A`. Let `L` be a finite extension of `F` with a primitive
element `θ` integral over `A`, with minimal polynomial `p = minpoly A θ ∈ A[X]`. There is a nonzero
`Δ ∈ A` (the discriminant of the power basis of `θ`) such that `Δ x ∈ A[θ]` for every `x ∈ L`
integral over `A`. Consequently, at every rational point `q` with `Δ(q) ≠ 0` and for every root
`α` of the specialized polynomial `p(q, X)` in a field `E` of characteristic zero, there is a ring
map from the integral closure of `A` in `L` to `E` that is `t ↦ q` on `A` and sends `θ` to `α`
(`x ↦ φ(Δ x) / Δ(q)`, with `φ : A[θ] ≅ A[X]/(p) → E`), and such a map is unique.

This is how Lemma 3.1 of Report 3 maps a finitely generated domain (Noether-normalized over `A`) to
a number field: it replaces the report's "avoid the zeros of all denominators".
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Polynomial

/-- The polynomial ring `ℚ[t₁, …, t_m]` and its specialization at `q : ℚ^m` into a `ℚ`-algebra. -/
noncomputable abbrev specAt {m : ℕ} (q : Fin m → ℚ) (E : Type*) [CommRing E] [Algebra ℚ E] :
    MvPolynomial (Fin m) ℚ →+* E :=
  (algebraMap ℚ E).comp (MvPolynomial.eval q)

section RingHomOfMulMem

variable {A L E : Type*} [CommRing A] [CommRing L] [Field E] [Algebra A L] [Algebra A E]
  {R : Subalgebra A L} (φ : R →ₐ[A] E) (d : A)

/-- An `A`-algebra map on `R` sends `d v` to `d • φ v`. -/
theorem algHom_algebraMap_mul {v : L} (h : algebraMap A L d * v ∈ R) (hv : v ∈ R) :
    φ ⟨_, h⟩ = algebraMap A E d * φ ⟨v, hv⟩ := by
  rw [show (⟨_, h⟩ : R) = algebraMap A R d * ⟨v, hv⟩ from Subtype.ext rfl, map_mul,
    AlgHom.commutes]

/-- If `d S ⊆ R` and `d` does not vanish in `E`, an `A`-algebra map `φ : R → E` extends to a ring
map on `S`, given by `x ↦ φ (d x) / d`. -/
theorem exists_ringHom_of_algebraMap_mul_mem {S : Subalgebra A L}
    (hd : ∀ x ∈ S, algebraMap A L d * x ∈ R) (hc : algebraMap A E d ≠ 0) :
    ∃ τ : S →+* E, ∀ x (hx : x ∈ S), τ ⟨x, hx⟩ = φ ⟨_, hd x hx⟩ * (algebraMap A E d)⁻¹ := by
  refine ⟨
    { toFun := fun x => φ ⟨_, hd x.1 x.2⟩ * (algebraMap A E d)⁻¹
      map_one' := ?_
      map_mul' := fun x y => ?_
      map_zero' := ?_
      map_add' := fun x y => ?_ }, fun _ _ => rfl⟩
  · change φ ⟨_, hd 1 S.one_mem⟩ * _ = 1
    rw [algHom_algebraMap_mul φ d _ R.one_mem, show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one,
      mul_one, mul_inv_cancel₀ hc]
  · have hxy : x.1 * y.1 ∈ S := S.mul_mem x.2 y.2
    have e : φ ⟨_, hd x.1 x.2⟩ * φ ⟨_, hd y.1 y.2⟩ = algebraMap A E d * φ ⟨_, hd _ hxy⟩ := by
      rw [← map_mul, ← algHom_algebraMap_mul φ d (R.mul_mem (R.algebraMap_mem d) (hd _ hxy))]
      congr 1
      exact Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; ring)
    change φ ⟨_, hd _ hxy⟩ * (algebraMap A E d)⁻¹ = _
    calc φ ⟨_, hd _ hxy⟩ * (algebraMap A E d)⁻¹
        = (algebraMap A E d * φ ⟨_, hd _ hxy⟩) * (algebraMap A E d)⁻¹ * (algebraMap A E d)⁻¹ := by
          field_simp
      _ = _ := by rw [← e]; ring
  · change φ ⟨_, hd 0 S.zero_mem⟩ * _ = 0
    rw [show (⟨_, hd 0 S.zero_mem⟩ : R) = 0 from Subtype.ext (mul_zero _), map_zero, zero_mul]
  · change φ ⟨_, hd (x + y).1 (x + y).2⟩ * (algebraMap A E d)⁻¹ =
      φ ⟨_, hd x.1 x.2⟩ * (algebraMap A E d)⁻¹ + φ ⟨_, hd y.1 y.2⟩ * (algebraMap A E d)⁻¹
    rw [← add_mul, ← map_add]
    congr 2
    exact Subtype.ext (mul_add _ _ _)

end RingHomOfMulMem

section Presentation

variable {m : ℕ} {L : Type*} [Field L] [Algebra (MvPolynomial (Fin m) ℚ) L]
  [Algebra (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [IsScalarTower (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L]

/-- **The discriminant bound.** For a primitive element `θ` of `L / F` integral over `A`, a nonzero
`Δ ∈ A` multiplies every element of `L` integral over `A` into `A[θ]`. -/
theorem exists_mul_mem_adjoin_of_isIntegral {θ : L} (hθ : IsIntegral (MvPolynomial (Fin m) ℚ) θ)
    (hgen : Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ} = ⊤) :
    ∃ Δ : MvPolynomial (Fin m) ℚ, Δ ≠ 0 ∧ ∀ x : L, IsIntegral (MvPolynomial (Fin m) ℚ) x →
      algebraMap (MvPolynomial (Fin m) ℚ) L Δ * x ∈
        Algebra.adjoin (MvPolynomial (Fin m) ℚ) {θ} := by
  let B := PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral θ) hgen
  have hB : B.gen = θ := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hint : IsIntegral (MvPolynomial (Fin m) ℚ)
      (Algebra.discr (FractionRing (MvPolynomial (Fin m) ℚ)) B.basis) :=
    Algebra.discr_isIntegral (FractionRing (MvPolynomial (Fin m) ℚ)) (fun i => by
      rw [PowerBasis.coe_basis, hB]
      exact hθ.pow _)
  obtain ⟨Δ, hΔ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨Δ, ?_, fun x hx => ?_⟩
  · rintro rfl
    rw [map_zero] at hΔ
    exact Algebra.discr_not_zero_of_basis _ B.basis hΔ.symm
  · have := Algebra.discr_mul_isIntegral_mem_adjoin (R := MvPolynomial (Fin m) ℚ)
      (K := FractionRing (MvPolynomial (Fin m) ℚ)) (L := L) (B := B) (hB ▸ hθ) hx
    rwa [hB, ← hΔ, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] at this

/-- **Existence of the specialization.** With `Δ` as in `exists_mul_mem_adjoin_of_isIntegral`, at a
rational point `q` with `Δ(q) ≠ 0`, every root `α` of `p(q, X)` in a field `E` of characteristic
zero is the image of `θ` under a ring map from the integral closure of `A` in `L` to `E` that is
`t ↦ q` on `A`. -/
theorem exists_specialization {θ : L} (hθ : IsIntegral (MvPolynomial (Fin m) ℚ) θ)
    {Δ : MvPolynomial (Fin m) ℚ} (hΔ : ∀ x : L, IsIntegral (MvPolynomial (Fin m) ℚ) x →
      algebraMap (MvPolynomial (Fin m) ℚ) L Δ * x ∈
        Algebra.adjoin (MvPolynomial (Fin m) ℚ) {θ})
    {q : Fin m → ℚ} (hq : MvPolynomial.eval q Δ ≠ 0) {E : Type*} [Field E] [Algebra ℚ E]
    {α : E} (hα : (minpoly (MvPolynomial (Fin m) ℚ) θ).eval₂ (specAt q E) α = 0) :
    ∃ τ : integralClosure (MvPolynomial (Fin m) ℚ) L →+* E,
      (∀ a, τ (algebraMap _ _ a) = specAt q E a) ∧ τ ⟨θ, hθ⟩ = α := by
  let : Algebra (MvPolynomial (Fin m) ℚ) E := (specAt q E).toAlgebra
  have hc : specAt q E Δ ≠ 0 := by
    rwa [specAt, RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (algebraMap ℚ E).injective]
  have : Module.IsTorsionFree (MvPolynomial (Fin m) ℚ) L :=
    .trans_faithfulSMul (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L
  let R := Algebra.adjoin (MvPolynomial (Fin m) ℚ) ({θ} : Set L)
  let pb := Algebra.adjoin.powerBasis' hθ
  have hgen : pb.gen = ⟨θ, Algebra.self_mem_adjoin_singleton _ θ⟩ :=
    Algebra.adjoin.powerBasis'_gen hθ
  have hmin : minpoly (MvPolynomial (Fin m) ℚ) pb.gen = minpoly (MvPolynomial (Fin m) ℚ) θ := by
    rw [← minpoly.algHom_eq R.val Subtype.val_injective pb.gen, hgen]
    rfl
  have hy : Polynomial.aeval α (minpoly (MvPolynomial (Fin m) ℚ) pb.gen) = 0 := by
    rwa [hmin, Polynomial.aeval_def]
  let φ := pb.lift α hy
  obtain ⟨τ, hτ⟩ := exists_ringHom_of_algebraMap_mul_mem φ Δ
    (S := integralClosure (MvPolynomial (Fin m) ℚ) L) (fun x hx => hΔ x hx) hc
  refine ⟨τ, fun a => (hτ _ isIntegral_algebraMap).trans ?_, (hτ θ hθ).trans ?_⟩
  · rw [algHom_algebraMap_mul φ Δ _ (R.algebraMap_mem a),
      show (⟨_, R.algebraMap_mem a⟩ : R) = algebraMap (MvPolynomial (Fin m) ℚ) R a from rfl,
      AlgHom.commutes]
    change specAt q E Δ * specAt q E a * (specAt q E Δ)⁻¹ = _
    field_simp
  · rw [algHom_algebraMap_mul φ Δ _ (Algebra.self_mem_adjoin_singleton _ θ), ← hgen,
      pb.lift_gen]
    change specAt q E Δ * α * (specAt q E Δ)⁻¹ = α
    field_simp

/-- **Uniqueness of the specialization.** Two ring maps from a ring of elements of `L` integral
over `A` to a field, both `t ↦ q` on `A` with `Δ(q) ≠ 0`, that agree on `θ` agree everywhere. -/
theorem specialization_unique {θ : L} {Δ : MvPolynomial (Fin m) ℚ}
    (hΔ : ∀ x : L, IsIntegral (MvPolynomial (Fin m) ℚ) x →
      algebraMap (MvPolynomial (Fin m) ℚ) L Δ * x ∈
        Algebra.adjoin (MvPolynomial (Fin m) ℚ) {θ})
    {q : Fin m → ℚ} (hq : MvPolynomial.eval q Δ ≠ 0) {E : Type*} [Field E] [Algebra ℚ E]
    (S : Subalgebra (MvPolynomial (Fin m) ℚ) L)
    (hS : ∀ x ∈ S, IsIntegral (MvPolynomial (Fin m) ℚ) x)
    (hθS : θ ∈ S) (τ₁ τ₂ : S →+* E) (h₁ : ∀ a, τ₁ (algebraMap _ _ a) = specAt q E a)
    (h₂ : ∀ a, τ₂ (algebraMap _ _ a) = specAt q E a) (hθ : τ₁ ⟨θ, hθS⟩ = τ₂ ⟨θ, hθS⟩) :
    τ₁ = τ₂ := by
  have hc : specAt q E Δ ≠ 0 := by
    rwa [specAt, RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (algebraMap ℚ E).injective]
  have hle : Algebra.adjoin (MvPolynomial (Fin m) ℚ) ({θ} : Set L) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hθS)
  have hagree : ∀ y (hy : y ∈ Algebra.adjoin (MvPolynomial (Fin m) ℚ) ({θ} : Set L)),
      τ₁ ⟨y, hle hy⟩ = τ₂ ⟨y, hle hy⟩ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.1 hx
      exact hθ
    | algebraMap a =>
      have : (⟨algebraMap (MvPolynomial (Fin m) ℚ) L a, hle (Subalgebra.algebraMap_mem _ a)⟩ : S)
          = algebraMap (MvPolynomial (Fin m) ℚ) S a := rfl
      rw [this, h₁, h₂]
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hle (Subalgebra.add_mem _ hx hy)⟩ : S) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
      rw [this, map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hle (Subalgebra.mul_mem _ hx hy)⟩ : S) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ := rfl
      rw [this, map_mul, map_mul, ihx, ihy]
  ext x
  apply mul_left_cancel₀ hc
  have key : ∀ τ : S →+* E, (∀ a, τ (algebraMap _ _ a) = specAt q E a) →
      specAt q E Δ * τ x = τ ⟨_, hle (hΔ x.1 (hS x.1 x.2))⟩ := by
    intro τ hτ
    rw [← hτ, ← map_mul]
    rfl
  rw [key τ₁ h₁, key τ₂ h₂]
  exact hagree _ (hΔ x.1 (hS x.1 x.2))

end Presentation

/-- **A primitive element in a given subalgebra.** If an `A`-subalgebra `S` of `L` spans `L` over
`F` (as an `F`-algebra), some `θ ∈ S` generates `L` over `F`. -/
theorem exists_mem_adjoin_eq_top {m : ℕ} {L : Type*} [Field L] [Algebra (MvPolynomial (Fin m) ℚ) L]
    [Algebra (FractionRing (MvPolynomial (Fin m) ℚ)) L]
    [IsScalarTower (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L]
    (S : Subalgebra (MvPolynomial (Fin m) ℚ) L)
    (hS : Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) (S : Set L) = ⊤) :
    ∃ θ ∈ S, Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ} = ⊤ := by
  classical
  have hfin : Finite (IntermediateField (FractionRing (MvPolynomial (Fin m) ℚ)) L) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _
      (Field.exists_primitive_element _ L)
  let T : Set (IntermediateField (FractionRing (MvPolynomial (Fin m) ℚ)) L) :=
    {K | ∃ s ∈ S, K = IntermediateField.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {s}}
  obtain ⟨K₀, hK₀⟩ := (Set.toFinite T).exists_maximal ⟨_, 0, S.zero_mem, rfl⟩
  obtain ⟨θ, hθS, rfl⟩ := hK₀.1
  refine ⟨θ, hθS, ?_⟩
  have hsub : ∀ s ∈ S,
      s ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ} := by
    intro s hs
    obtain ⟨n, n', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => IntermediateField.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ + n • s})
    set K := IntermediateField.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ + n • s}
    have h1 : θ + n • s ∈ K := IntermediateField.mem_adjoin_simple_self _ _
    have h2 : θ + n' • s ∈ K := heq ▸ IntermediateField.mem_adjoin_simple_self _ _
    have hsK : s ∈ K := by
      have h3 : ((n : FractionRing (MvPolynomial (Fin m) ℚ)) - n') • s ∈ K := by
        rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        convert K.sub_mem h1 h2 using 1
        abel
      have hne' : ((n : FractionRing (MvPolynomial (Fin m) ℚ)) - n') ≠ 0 :=
        sub_ne_zero.2 (by exact_mod_cast hne)
      have := K.smul_mem h3 (x := ((n : FractionRing (MvPolynomial (Fin m) ℚ)) - n')⁻¹)
      rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
    have hθK : θ ∈ K := by
      have := K.sub_mem h1 (K.nsmul_mem hsK n)
      rwa [add_sub_cancel_right] at this
    have hKT : K ∈ T := ⟨θ + n • s, S.add_mem hθS (S.nsmul_mem hs n), rfl⟩
    exact hK₀.2 hKT (IntermediateField.adjoin_simple_le_iff.2 hθK) hsK
  have hθint : IsAlgebraic (FractionRing (MvPolynomial (Fin m) ℚ)) θ :=
    Algebra.IsAlgebraic.isAlgebraic θ
  rw [eq_top_iff, ← hS, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint]
  exact Algebra.adjoin_le hsub

end BlockCountsUnitEquation
