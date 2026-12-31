/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Specialization.BasicPresentation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A separating family of specializations of a finitely generated `ℚ`-domain

Noether-normalize a finitely generated `ℚ`-domain `R` over `A = ℚ[t₁, …, t_m]`, choose a primitive
element `θ` of `L = Frac R` over `Frac A` integral over `A` and `Δ` as in
`exists_mul_mem_adjoin_of_isIntegral`. At every rational point `q` with `Δ(q) ≠ 0`, specializing
`θ` to a complex root `α_q` of `p(q, X)` maps the integral closure `T` of `A` in `L` to the number
field `ℚ(α_q)`, of degree `≤ deg p`. These maps separate the points of `T`: a nonzero `x ∈ T`
divides a nonzero `a ∈ A`, and `a Δ` does not vanish at every rational point.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Polynomial

/-- A monic polynomial of positive degree over `ℚ[σ]` has a complex root at every rational
specialization. -/
theorem exists_complex_root_map_eval {σ : Type*} {p : (MvPolynomial σ ℚ)[X]} (hpm : p.Monic)
    (hpdeg : 0 < p.natDegree) (q : σ → ℚ) :
    ∃ α : ℂ, (p.map (MvPolynomial.eval q)).eval₂ (algebraMap ℚ ℂ) α = 0 := by
  have hdeg : 0 < degree ((p.map (MvPolynomial.eval q)).map (algebraMap ℚ ℂ)) := by
    rw [degree_map, hpm.degree_map (MvPolynomial.eval q), degree_eq_natDegree hpm.ne_zero]
    exact_mod_cast hpdeg
  obtain ⟨α, hα⟩ := Complex.exists_root hdeg
  exact ⟨α, by rwa [IsRoot, eval_map] at hα⟩

/-- If `θ₀` generates `L` as a field over `Frac A`, the algebraic element `c • θ₀`, with `c ∈ A`
nonzero in `L`, generates `L` as an algebra over `Frac A`. -/
theorem algebra_adjoin_smul_eq_top {A L : Type*} [CommRing A] [IsDomain A] [Field L]
    [Algebra A L] [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L] {θ₀ : L}
    (hθ₀ : IntermediateField.adjoin (FractionRing A) {θ₀} = ⊤) {c : A}
    (hc : algebraMap A L c ≠ 0) (halg : IsAlgebraic (FractionRing A) (c • θ₀)) :
    Algebra.adjoin (FractionRing A) {c • θ₀} = ⊤ := by
  set θ := c • θ₀ with hθdef
  have hθF : IntermediateField.adjoin (FractionRing A) {θ} = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_simple_le_iff]
    have : θ₀ = (algebraMap A L c)⁻¹ * θ := by
      rw [hθdef, Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [this, IsScalarTower.algebraMap_apply A (FractionRing A) L]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.mem_adjoin_simple_self _ _)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hθF,
    IntermediateField.top_toSubalgebra]

/-- A nonzero element of the integral closure of `A` in `L` whose inverse is algebraic over `A`
divides a nonzero element of `A`. -/
theorem exists_algebraMap_eq_mul_of_ne_zero {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    {x : L} (hx : x ∈ integralClosure A L) (hx0 : x ≠ 0) (halg : IsAlgebraic A x⁻¹) :
    ∃ a ≠ (0 : A), ∃ y, algebraMap A (integralClosure A L) a = ⟨x, hx⟩ * y := by
  obtain ⟨a, ha, hz⟩ := halg.exists_integral_multiple
  refine ⟨a, ha, ⟨a • x⁻¹, hz⟩, Subtype.ext ?_⟩
  simp [Algebra.smul_def, hx0, mul_left_comm x]

/-- **Specialization to a number field.** With `Δ` as in `exists_mul_mem_adjoin_of_isIntegral`, at
a rational point `q` with `Δ(q) ≠ 0`, a complex root `α` of `p(q, X)` is the image of `θ` under a
ring map from the integral closure of `A` in `L` to `ℚ(α)` that is `t ↦ q` on `A`. -/
theorem exists_specialization_adjoin_root {m : ℕ} {L : Type*} [Field L]
    [Algebra (MvPolynomial (Fin m) ℚ) L] [Algebra (FractionRing (MvPolynomial (Fin m) ℚ)) L]
    [IsScalarTower (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L]
    {θ : L} (hθ : IsIntegral (MvPolynomial (Fin m) ℚ) θ)
    {Δ : MvPolynomial (Fin m) ℚ} (hΔ : ∀ x : L, IsIntegral (MvPolynomial (Fin m) ℚ) x →
      algebraMap (MvPolynomial (Fin m) ℚ) L Δ * x ∈
        Algebra.adjoin (MvPolynomial (Fin m) ℚ) {θ})
    {q : Fin m → ℚ} (hq : MvPolynomial.eval q Δ ≠ 0) {α : ℂ}
    (hα : ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q)).eval₂
      (algebraMap ℚ ℂ) α = 0) :
    ∃ τ : integralClosure (MvPolynomial (Fin m) ℚ) L →+* IntermediateField.adjoin ℚ {α},
      (∀ a, τ (algebraMap _ _ a) = specAt q (IntermediateField.adjoin ℚ {α}) a) ∧
        τ ⟨θ, hθ⟩ = ⟨α, IntermediateField.mem_adjoin_simple_self _ _⟩ := by
  apply exists_specialization hθ hΔ hq
  apply Subtype.val_injective
  rw [eval₂_map] at hα
  have h2 := Polynomial.hom_eval₂ (minpoly (MvPolynomial (Fin m) ℚ) θ)
    (specAt q (IntermediateField.adjoin ℚ {α})) (algebraMap (IntermediateField.adjoin ℚ {α}) ℂ)
    ⟨α, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h3 : (algebraMap (IntermediateField.adjoin ℚ {α}) ℂ).comp
      (specAt q (IntermediateField.adjoin ℚ {α})) =
        (algebraMap ℚ ℂ).comp (MvPolynomial.eval q) := by
    rw [specAt, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  rw [h3] at h2
  simpa [hα] using h2

/-- A finitely generated `ℚ`-domain `R` lies in a subring `T` of `Frac R` closed under roots that
has a family of ring maps to number fields of bounded degree separating its points. -/
theorem exists_separating_specializations (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] :
    ∃ (T : Subring (FractionRing R)) (D : ℕ) (ι : Type) (k : ι → IntermediateField ℚ ℂ)
      (φ : ∀ i, T →+* k i), (∀ r, algebraMap R (FractionRing R) r ∈ T) ∧
      (∀ (y : FractionRing R) (ℓ : ℕ), 0 < ℓ → y ^ ℓ ∈ T → y ∈ T) ∧
      (∀ i, FiniteDimensional ℚ (k i)) ∧ (∀ i, Module.finrank ℚ (k i) ≤ D) ∧
      ∀ x : T, (∀ i, φ i x = 0) → x = 0 := by
  classical
  obtain ⟨m, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg ℚ R
  set A := MvPolynomial (Fin m) ℚ
  set L := FractionRing R
  let _ : Algebra A R := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A R := ⟨hgi⟩
  have : IsScalarTower ℚ A R := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType ℚ A R
  have : Module.Finite A R := Algebra.IsIntegral.finite
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hg
  have hinjL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp hg
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinjL
  let _ : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  have : FiniteDimensional (FractionRing A) L := inferInstance
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element (FractionRing A) L
  obtain ⟨c, hc, hθ⟩ := ((IsFractionRing.isAlgebraic_iff A (FractionRing A) L).mpr
    (Algebra.IsAlgebraic.isAlgebraic θ₀)).exists_integral_multiple
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_mul_mem_adjoin_of_isIntegral hθ
    (algebra_adjoin_smul_eq_top hθ₀ ((map_ne_zero_iff _ hinjL).mpr hc)
      (Algebra.IsAlgebraic.isAlgebraic _))
  set p := minpoly A (c • θ₀)
  have hpm : p.Monic := minpoly.monic hθ
  choose α hα using exists_complex_root_map_eval hpm (minpoly.natDegree_pos hθ)
  have hαint : ∀ q, IsIntegral ℚ (α q) := fun q => ⟨_, hpm.map _, hα q⟩
  let ι := {q : Fin m → ℚ // MvPolynomial.eval q Δ ≠ 0}
  let k : ι → IntermediateField ℚ ℂ := fun q => IntermediateField.adjoin ℚ {α q.1}
  choose τ hτA hτθ using fun q : ι => exists_specialization_adjoin_root hθ hΔ q.2 (hα q.1)
  refine ⟨(integralClosure A L).toSubring, p.natDegree, ι, k, τ,
    fun r => (show IsIntegral A r from hgi r).algebraMap, fun y ℓ hℓ hy => IsIntegral.of_pow hℓ hy,
    fun q => IntermediateField.adjoin.finiteDimensional (hαint q.1), fun q => ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank (hαint q.1)]
    exact (natDegree_le_natDegree (minpoly.min ℚ (α q.1) (hpm.map _) (hα q.1))).trans
      (hpm.natDegree_map _).le
  · rintro ⟨x, hx⟩ hx0
    by_contra hne
    obtain ⟨a, ha, y, hmul⟩ := exists_algebraMap_eq_mul_of_ne_zero hx
      (fun h => hne (Subtype.ext h)) ((IsFractionRing.isAlgebraic_iff A (FractionRing A) L).mpr
        (Algebra.IsAlgebraic.isAlgebraic _))
    refine mul_ne_zero ha hΔ0 (MvPolynomial.funext fun q => ?_)
    by_cases hq : MvPolynomial.eval q Δ = 0
    · simp [hq]
    · have h1 := congrArg (τ ⟨q, hq⟩) hmul
      rw [hτA, map_mul, hx0 ⟨q, hq⟩, zero_mul] at h1
      have : MvPolynomial.eval q a = 0 := by simpa [specAt] using h1
      simp [this]

end BlockCountsUnitEquation
