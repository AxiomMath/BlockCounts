/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Specialization.BasicPresentation
public import BlockCountsUnitEquation.ExternalInputs.HilbertIrreducibility
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The Hilbert-irreducibility step of Lemma 3.1

For a large prime `ℓ` and finitely many `z ∈ R` that are not `ℓ`-th powers in `L = Frac R`,
Noether-normalize `R` over `A = ℚ[t]` with a primitive element `θ`, and for each `z` let
`L_z = L[X]/(X^ℓ − z)` (a field by the Kummer criterion, `[L_z : Frac A] = ℓ n`,
`n = [L : Frac A]`) with a primitive element `θ_z ∈ R[z^{1/ℓ}]`. Hilbert irreducibility gives one
rational point `q` (off the discriminants) at which `p_θ(q, X)` and every `p_{θ_z}(q, X)` stay
irreducible. This gives `τ : R → k = ℚ[X]/p_θ(q, X)`, `[k : ℚ] = n < ℓ − 1`, so `k` has no
primitive `ℓ`-th root of unity; and `τ_z : R[z^{1/ℓ}] → k_z` with `[k_z : ℚ] = ℓ n` and
`τ_z = σ ∘ τ` on `R` (`specialization_unique`). If `τ z = c ^ ℓ`, then
`k_z = σ(k)(τ_z z^{1/ℓ}) ⊆ σ(k)(ζ_ℓ)` has degree `≤ n (ℓ − 1) < ℓ n`, a contradiction.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation

/-- The degree of `K[X]/(f)` over a field `K` is the degree of `f`. -/
theorem finrank_adjoinRoot_eq_natDegree {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) :
    Module.finrank K (AdjoinRoot f) = f.natDegree := by
  rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim]

/-- A generator of a finite field extension has minimal polynomial of degree the degree of the
extension. -/
theorem natDegree_minpoly_eq_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : Algebra.adjoin K {x} = ⊤) :
    (minpoly K x).natDegree = Module.finrank K L := by
  have hint : IsIntegral K x := .of_finite K x
  have h : IntermediateField.adjoin K {x} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hx]
    rfl
  rw [← IntermediateField.adjoin.finrank hint, h, IntermediateField.finrank_top']

/-- A number field of degree `< ℓ - 1` has no nontrivial `ℓ`-th root of unity, `ℓ` prime: a
primitive `ℓ`-th root of unity has degree `φ(ℓ) = ℓ - 1` over `ℚ`. -/
theorem eq_one_of_pow_eq_one {k : Type*} [Field k] [CharZero k] [FiniteDimensional ℚ k] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hk : Module.finrank ℚ k < ℓ - 1) (ζ : k) (hζ : ζ ^ ℓ = 1) : ζ = 1 := by
  by_contra hne
  have hprim : IsPrimitiveRoot ζ ℓ :=
    ((Nat.dvd_prime hℓ).1 (orderOf_dvd_of_pow_eq_one hζ)).resolve_left
      (mt orderOf_eq_one_iff.1 hne) ▸ IsPrimitiveRoot.orderOf ζ
  have h1 : (minpoly ℚ ζ).natDegree = ℓ - 1 := by
    rw [← cyclotomic_eq_minpoly_rat hprim hℓ.pos, natDegree_cyclotomic, Nat.totient_prime hℓ]
  have h2 : (minpoly ℚ ζ).natDegree ≤ Module.finrank ℚ k := minpoly.natDegree_le ζ
  omega

/-- If `γ ^ ℓ = a ^ ℓ` with `a` in the base field `K` and `ℓ ≥ 2`, then `γ` has degree `≤ ℓ - 1`
over `K`: its minimal polynomial divides `X ^ ℓ - a ^ ℓ` and is not equal to it, since
`X ^ ℓ - a ^ ℓ` has the root `a` in `K`. -/
theorem natDegree_minpoly_le_of_pow_eq {K E : Type*} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {γ : E} {a : K} (h : γ ^ ℓ = algebraMap K E a ^ ℓ) :
    IsIntegral K γ ∧ (minpoly K γ).natDegree ≤ ℓ - 1 := by
  set f : K[X] := X ^ ℓ - C (a ^ ℓ)
  have hfm : f.Monic := monic_X_pow_sub_C _ (by omega)
  have hfdeg : f.natDegree = ℓ := natDegree_X_pow_sub_C _
  have hroot : aeval γ f = 0 := by simp [f, h]
  have hint : IsIntegral K γ := ⟨f, hfm, hroot⟩
  refine ⟨hint, ?_⟩
  have hdvd : minpoly K γ ∣ f := minpoly.dvd K γ hroot
  have hle : (minpoly K γ).natDegree ≤ ℓ := hfdeg ▸ natDegree_le_of_dvd hdvd hfm.ne_zero
  rcases hle.lt_or_eq with hlt | heq
  · omega
  · exfalso
    have hfeq : f = minpoly K γ :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hfm hdvd (by omega)
    have hirr : Irreducible f := hfeq ▸ minpoly.irreducible hint
    have hra : f.IsRoot a := by simp [f]
    have h1 := degree_eq_one_of_irreducible_of_root hirr hra
    rw [degree_eq_natDegree hfm.ne_zero, hfdeg] at h1
    norm_cast at h1
    omega

/-- A field generated over `K` by `γ` with `γ ^ ℓ = a ^ ℓ`, `a ∈ K`, `ℓ ≥ 2`, has degree
`≤ ℓ - 1` over `K`. -/
theorem finrank_le_of_pow_eq {K E : Type*} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {γ : E} {a : K} (h : γ ^ ℓ = algebraMap K E a ^ ℓ)
    (htop : IntermediateField.adjoin K {γ} = ⊤) : Module.finrank K E ≤ ℓ - 1 := by
  obtain ⟨hγ, hdeg⟩ := natDegree_minpoly_le_of_pow_eq hℓ h
  rwa [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hγ]

/-- If `E` is generated over the image of `σ : k →ₐ[ℚ] E` by `γ` with `γ ^ ℓ = σ c ^ ℓ`, then
`[E : ℚ] ≤ [k : ℚ] (ℓ - 1)`. -/
theorem finrank_le_of_adjoin_fieldRange_eq_top {k E : Type*} [Field k] [Field E] [Algebra ℚ k]
    [Algebra ℚ E] (σ : k →ₐ[ℚ] E) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {γ : E} {c : k} (hγ : γ ^ ℓ = σ c ^ ℓ)
    (htop : IntermediateField.adjoin σ.fieldRange {γ} = ⊤) :
    Module.finrank ℚ E ≤ Module.finrank ℚ k * (ℓ - 1) := by
  have hk : Module.finrank ℚ σ.fieldRange = Module.finrank ℚ σ.range := by
    rw [← AlgHom.fieldRange_toSubalgebra]
    rfl
  rw [← Module.finrank_mul_finrank ℚ σ.fieldRange E, hk,
    ← (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq]
  exact Nat.mul_le_mul_left _ (finrank_le_of_pow_eq (a := ⟨σ c, ⟨c, rfl⟩⟩) hℓ hγ htop)

/-- The root of `p(q, X)` is a root of `p` under the specialization `t ↦ q`. -/
theorem eval₂_specAt_root_eq_zero {m : ℕ} (p : (MvPolynomial (Fin m) ℚ)[X]) (q : Fin m → ℚ) :
    p.eval₂ (specAt q (AdjoinRoot (p.map (MvPolynomial.eval q)))) (AdjoinRoot.root _) = 0 := by
  rw [specAt, ← eval₂_map]
  exact AdjoinRoot.eval₂_root _

/-- A specialization `τ'` sending `x₁` into `K` sends the `A`-algebra generated by `x₁, x₂` into
`K⟮τ' x₂⟯`. -/
theorem mem_adjoin_of_mem_adjoin_pair {m : ℕ} {L' E : Type*} [CommRing L']
    [Algebra (MvPolynomial (Fin m) ℚ) L'] [Field E] [Algebra ℚ E] {q : Fin m → ℚ}
    (τ' : integralClosure (MvPolynomial (Fin m) ℚ) L' →+* E)
    (hτ' : ∀ a, τ' (algebraMap _ _ a) = specAt q E a) (K : IntermediateField ℚ E) {x₁ x₂ : L'}
    (h₁ : IsIntegral (MvPolynomial (Fin m) ℚ) x₁) (h₂ : IsIntegral (MvPolynomial (Fin m) ℚ) x₂)
    (hK : τ' ⟨x₁, h₁⟩ ∈ K) {x : L'} (hx : x ∈ Algebra.adjoin (MvPolynomial (Fin m) ℚ) {x₁, x₂})
    (hxi : IsIntegral (MvPolynomial (Fin m) ℚ) x) :
    τ' ⟨x, hxi⟩ ∈ IntermediateField.adjoin K {τ' ⟨x₂, h₂⟩} := by
  have hS : ∀ y ∈ Algebra.adjoin (MvPolynomial (Fin m) ℚ) {x₁, x₂},
      IsIntegral (MvPolynomial (Fin m) ℚ) y := fun y hy =>
    Algebra.adjoin_le (S := integralClosure (MvPolynomial (Fin m) ℚ) L')
      (by rintro _ (rfl | rfl); exacts [h₁, h₂]) hy
  suffices ∀ y (hy : y ∈ Algebra.adjoin (MvPolynomial (Fin m) ℚ) {x₁, x₂}),
      τ' ⟨y, hS y hy⟩ ∈ IntermediateField.adjoin K {τ' ⟨x₂, h₂⟩} from this x hx
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact IntermediateField.algebraMap_mem _ (⟨_, hK⟩ : K)
    · exact IntermediateField.mem_adjoin_simple_self K _
  | algebraMap r =>
    rw [show τ' ⟨algebraMap _ L' r, hS _ (Subalgebra.algebraMap_mem _ r)⟩ = specAt q E r from
      hτ' r, specAt, RingHom.comp_apply, IsScalarTower.algebraMap_apply ℚ K E]
    exact IntermediateField.algebraMap_mem _ _
  | add y y' hy hy' ih ih' =>
    rw [show τ' ⟨y + y', hS _ (add_mem hy hy')⟩ = τ' ⟨y, hS _ hy⟩ + τ' ⟨y', hS _ hy'⟩ from
      τ'.map_add ⟨y, hS _ hy⟩ ⟨y', hS _ hy'⟩]
    exact add_mem ih ih'
  | mul y y' hy hy' ih ih' =>
    rw [show τ' ⟨y * y', hS _ (mul_mem hy hy')⟩ = τ' ⟨y, hS _ hy⟩ * τ' ⟨y', hS _ hy'⟩ from
      τ'.map_mul ⟨y, hS _ hy⟩ ⟨y', hS _ hy'⟩]
    exact mul_mem ih ih'

/-- **Hilbert irreducibility for a family.** Given `p₀` and a family `p z` of polynomials
irreducible over `F` and nonzero `Δ`, `g z ∈ A`, there is a rational point `q` off `Δ` and every
`g z` at which `p₀(q, X)` and every `p z (q, X)` are irreducible. -/
theorem exists_eval_ne_zero_forall_irreducible (hHIT : HilbertIrreducibility) {s : ℕ}
    {ι : Type*} (Z : Finset ι) {p₀ : (MvPolynomial (Fin s) ℚ)[X]}
    (hp₀ : Irreducible (p₀.map (algebraMap _ (FractionRing (MvPolynomial (Fin s) ℚ)))))
    {Δ : MvPolynomial (Fin s) ℚ} (hΔ : Δ ≠ 0) (p : ∀ z ∈ Z, (MvPolynomial (Fin s) ℚ)[X])
    (g : ∀ z ∈ Z, MvPolynomial (Fin s) ℚ) (hg : ∀ z (hz : z ∈ Z), g z hz ≠ 0)
    (hp : ∀ z (hz : z ∈ Z),
      Irreducible ((p z hz).map (algebraMap _ (FractionRing (MvPolynomial (Fin s) ℚ))))) :
    ∃ q : Fin s → ℚ, MvPolynomial.eval q Δ ≠ 0 ∧
      (∀ z (hz : z ∈ Z), MvPolynomial.eval q (g z hz) ≠ 0) ∧
      Irreducible (p₀.map (MvPolynomial.eval q)) ∧
      ∀ z (hz : z ∈ Z), Irreducible ((p z hz).map (MvPolynomial.eval q)) := by
  classical
  obtain ⟨q, hqg, hqP⟩ := hHIT s (insert p₀ (Z.attach.image fun z => p z.1 z.2))
    (Δ * ∏ z ∈ Z.attach, g z.1 z.2)
    (mul_ne_zero hΔ (Finset.prod_ne_zero_iff.2 fun z _ => hg z.1 z.2)) (by
      intro p' hp'
      rcases Finset.mem_insert.1 hp' with rfl | hp'
      · exact hp₀
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hp'
        exact hp z.1 z.2)
  rw [map_mul, map_prod] at hqg
  exact ⟨q, left_ne_zero_of_mul hqg, fun z hz =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hqg) ⟨z, hz⟩ (Finset.mem_attach _ _),
    hqP _ (Finset.mem_insert_self _ _), fun z hz =>
    hqP _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))⟩

/-- An intermediate field of `ℚ[X]/(f)` containing the root is everything. -/
theorem intermediateField_eq_top_of_root_mem {f : ℚ[X]} [Fact (Irreducible f)]
    {K : IntermediateField ℚ (AdjoinRoot f)} (E : IntermediateField K (AdjoinRoot f))
    (h : AdjoinRoot.root f ∈ E) : E = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Algebra.adjoin ℚ {AdjoinRoot.root f} :=
    AdjoinRoot.adjoinRoot_eq_top (f := f) ▸ Algebra.mem_top
  exact Algebra.adjoin_le (S := (E.restrictScalars ℚ).toSubalgebra)
    (Set.singleton_subset_iff.2 h) hy

section Fields

variable {m : ℕ} {L : Type*} [Field L] [Algebra (MvPolynomial (Fin m) ℚ) L]
  [Algebra (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [IsScalarTower (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L]

/-- The integral closure of `A` in `L` generates `L` over `F = Frac A`. -/
theorem adjoin_integralClosure_eq_top :
    Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ))
      ((integralClosure (MvPolynomial (Fin m) ℚ) L : Set L)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have halg : IsAlgebraic (MvPolynomial (Fin m) ℚ) x :=
    (IsFractionRing.isAlgebraic_iff (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ)) L).2 (IsAlgebraic.of_finite _ x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  set r : FractionRing (MvPolynomial (Fin m) ℚ) := algebraMap _ _ y
  have hr : r ≠ 0 := (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hy0))
  have hx : x = algebraMap _ L r⁻¹ * (y • x) := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ)) L, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr,
      map_one, one_mul]
  rw [hx]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin hy)

omit [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L] in
/-- The degree of the minimal polynomial over `A` of a primitive element integral over `A`. -/
theorem finrank_adjoinRoot_map_eval {x : L} (hx : IsIntegral (MvPolynomial (Fin m) ℚ) x)
    (hgen : Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {x} = ⊤)
    [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L] (q : Fin m → ℚ) :
    Module.finrank ℚ (AdjoinRoot ((minpoly (MvPolynomial (Fin m) ℚ) x).map (MvPolynomial.eval q)))
      = Module.finrank (FractionRing (MvPolynomial (Fin m) ℚ)) L := by
  rw [finrank_adjoinRoot_eq_natDegree ((minpoly.monic hx).map _).ne_zero,
    (minpoly.monic hx).natDegree_map, ← natDegree_minpoly_eq_finrank hgen,
    minpoly.isIntegrallyClosed_eq_field_fractions' _ hx, (minpoly.monic hx).natDegree_map]

omit [Algebra (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [IsScalarTower (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L] in
/-- A specialization of the integral closure kills `p(q, X)` at the image of a root of `p`. -/
theorem eval₂_map_eval_eq_zero {x : L} (hx : IsIntegral (MvPolynomial (Fin m) ℚ) x)
    {p : (MvPolynomial (Fin m) ℚ)[X]} (hp : aeval x p = 0) {q : Fin m → ℚ} {E : Type*} [Field E]
    [Algebra ℚ E] (τ : integralClosure (MvPolynomial (Fin m) ℚ) L →+* E)
    (hτ : ∀ a, τ (algebraMap _ _ a) = specAt q E a) :
    (p.map (MvPolynomial.eval q)).eval₂ (algebraMap ℚ E) (τ ⟨x, hx⟩) = 0 := by
  have h0 : aeval (⟨x, hx⟩ : integralClosure (MvPolynomial (Fin m) ℚ) L) p = 0 :=
    Subtype.ext (by rw [Polynomial.aeval_subalgebra_coe]; simpa using hp)
  rw [eval₂_map, show (algebraMap ℚ E).comp (MvPolynomial.eval q) = τ.comp (algebraMap _ _) from
    (RingHom.ext hτ).symm, ← hom_eval₂, ← aeval_def, h0, map_zero]

/-- A specialization `τ'` of the integral closure in an extension `L'` of `L` restricts on `L` to
`σ ∘ τ`, for the specialization `τ` with `θ ↦ root` and an embedding `σ` of its residue field. -/
theorem exists_algHom_comp_eq_of_specialization {L' E : Type*} [Field L'] [Algebra L L']
    [Algebra (MvPolynomial (Fin m) ℚ) L'] [IsScalarTower (MvPolynomial (Fin m) ℚ) L L'] [Field E]
    [Algebra ℚ E] {θ : L} (hθ : IsIntegral (MvPolynomial (Fin m) ℚ) θ)
    {Δ : MvPolynomial (Fin m) ℚ} (hΔ : ∀ x : L, IsIntegral (MvPolynomial (Fin m) ℚ) x →
      algebraMap (MvPolynomial (Fin m) ℚ) L Δ * x ∈ Algebra.adjoin (MvPolynomial (Fin m) ℚ) {θ})
    {q : Fin m → ℚ} (hq : MvPolynomial.eval q Δ ≠ 0)
    (τ : integralClosure (MvPolynomial (Fin m) ℚ) L →+*
      AdjoinRoot ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q)))
    (hτA : ∀ a, τ (algebraMap _ _ a) = specAt q _ a) (hτθ : τ ⟨θ, hθ⟩ = AdjoinRoot.root _)
    (τ' : integralClosure (MvPolynomial (Fin m) ℚ) L' →+* E)
    (hτ'A : ∀ a, τ' (algebraMap _ _ a) = specAt q E a) :
    ∃ σ : AdjoinRoot ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q)) →ₐ[ℚ] E,
      ∀ x : integralClosure (MvPolynomial (Fin m) ℚ) L,
        σ (τ x) = τ' ⟨algebraMap L L' x, x.2.algebraMap⟩ := by
  let ι : integralClosure (MvPolynomial (Fin m) ℚ) L →+*
      integralClosure (MvPolynomial (Fin m) ℚ) L' :=
    { toFun := fun x => ⟨algebraMap L L' x, x.2.algebraMap⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hθ' : IsIntegral (MvPolynomial (Fin m) ℚ) (algebraMap L L' θ) := hθ.algebraMap
  set β := τ' ⟨algebraMap L L' θ, hθ'⟩
  have hβ : ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q)).eval₂
      (Algebra.ofId ℚ E : ℚ →+* E) β = 0 :=
    eval₂_map_eval_eq_zero hθ' (by rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]) τ' hτ'A
  set σ := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ E) β hβ
  have hσroot : σ (AdjoinRoot.root _) = β := AdjoinRoot.liftAlgHom_root _ _ _ _
  have huniq : (σ : AdjoinRoot ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q))
      →+* E).comp τ = τ'.comp ι := by
    refine specialization_unique hΔ hq (integralClosure (MvPolynomial (Fin m) ℚ) L)
      (fun x hx => hx) hθ _ _ (fun a => ?_) (fun a => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, hτA, specAt, RingHom.coe_coe]
      exact σ.commutes _
    · exact (congrArg τ' (Subtype.ext (IsScalarTower.algebraMap_apply _ L L' a).symm)).trans
        (hτ'A a)
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
      rw [hτθ, hσroot]
      rfl
  exact ⟨σ, RingHom.congr_fun huniq⟩

omit [IsScalarTower (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L] in
/-- If `θ` generates `L` over `F`, then `L[X]/(f)` is generated over `F` by the `A`-algebra
generated by `θ` and the root. -/
theorem adjoin_adjoin_algebraMap_root_eq_top {θ : L}
    (hgen : Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ} = ⊤) (f : L[X]) :
    Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ))
      (Algebra.adjoin (MvPolynomial (Fin m) ℚ)
        {algebraMap L (AdjoinRoot f) θ, AdjoinRoot.root f} : Set (AdjoinRoot f)) = ⊤ := by
  rw [eq_top_iff]
  have hιL : ∀ c : L, algebraMap L (AdjoinRoot f) c ∈
      Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ))
        (Algebra.adjoin (MvPolynomial (Fin m) ℚ)
          {algebraMap L (AdjoinRoot f) θ, AdjoinRoot.root f} : Set (AdjoinRoot f)) := by
    intro c
    have hc : c ∈ Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ} :=
      hgen ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact Algebra.subset_adjoin (Algebra.subset_adjoin (by simp))
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  rintro y -
  have hy : y ∈ Algebra.adjoin L {AdjoinRoot.root f} := by
    rw [AdjoinRoot.adjoinRoot_eq_top]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact Algebra.subset_adjoin (Algebra.subset_adjoin (by simp))
  | algebraMap r => exact hιL r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- **The Kummer step for one `z`.** If `z ∈ L` is integral over `A` and not an `ℓ`-th power, there
are `p_z ∈ A[X]`, irreducible over `F`, and a nonzero `g_z ∈ A` such that at every rational point
`q` off `Δ g_z` where `p(q, X)` and `p_z(q, X)` are irreducible, every specialization
`τ : integralClosure A L → k = ℚ[X]/p(q, X)` (`θ ↦ root`) sends `z` to a non-`ℓ`-th power.
Here `p_z` is the minimal polynomial of a primitive element of `L_z = L[X]/(X ^ ℓ - z)` in
`A[θ, z^{1/ℓ}]`; if `τ z = c ^ ℓ`, then `k_z = ℚ[X]/p_z(q, X)` would be generated over the image
of `k` by an element `γ` with `γ ^ ℓ = c ^ ℓ`, of degree `≤ n (ℓ - 1) < n ℓ`. -/
theorem exists_poly_not_pow {θ : L} (hθ : IsIntegral (MvPolynomial (Fin m) ℚ) θ)
    (hgen : Algebra.adjoin (FractionRing (MvPolynomial (Fin m) ℚ)) {θ} = ⊤)
    {Δ : MvPolynomial (Fin m) ℚ} (hΔ : ∀ x : L, IsIntegral (MvPolynomial (Fin m) ℚ) x →
      algebraMap (MvPolynomial (Fin m) ℚ) L Δ * x ∈ Algebra.adjoin (MvPolynomial (Fin m) ℚ) {θ})
    {ℓ : ℕ} (hℓ : ℓ.Prime) (z : integralClosure (MvPolynomial (Fin m) ℚ) L)
    (hz : ∀ y : L, y ^ ℓ ≠ z) :
    ∃ pz : (MvPolynomial (Fin m) ℚ)[X], ∃ gz : MvPolynomial (Fin m) ℚ, gz ≠ 0 ∧
      Irreducible (pz.map (algebraMap (MvPolynomial (Fin m) ℚ)
        (FractionRing (MvPolynomial (Fin m) ℚ)))) ∧
      ∀ q : Fin m → ℚ, MvPolynomial.eval q Δ ≠ 0 → MvPolynomial.eval q gz ≠ 0 →
        Irreducible ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q)) →
        Irreducible (pz.map (MvPolynomial.eval q)) →
        ∀ τ : integralClosure (MvPolynomial (Fin m) ℚ) L →+*
            AdjoinRoot ((minpoly (MvPolynomial (Fin m) ℚ) θ).map (MvPolynomial.eval q)),
          (∀ a, τ (algebraMap _ _ a) = specAt q _ a) → τ ⟨θ, hθ⟩ = AdjoinRoot.root _ →
          ∀ c, c ^ ℓ ≠ τ z := by
  have hirrf : Irreducible (X ^ ℓ - C (z : L)) := irreducible_X_pow_sub_C_of_prime hℓ hz
  have : Fact (Irreducible (X ^ ℓ - C (z : L))) := ⟨hirrf⟩
  set L' := AdjoinRoot (X ^ ℓ - C (z : L))
  have : Module.Finite L L' := (AdjoinRoot.powerBasis hirrf.ne_zero).finite
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin m) ℚ)) L' := Module.Finite.trans L L'
  have hfinL' : Module.finrank (FractionRing (MvPolynomial (Fin m) ℚ)) L' =
      Module.finrank (FractionRing (MvPolynomial (Fin m) ℚ)) L * ℓ := by
    rw [← Module.finrank_mul_finrank (FractionRing (MvPolynomial (Fin m) ℚ)) L L',
      finrank_adjoinRoot_eq_natDegree hirrf.ne_zero, natDegree_X_pow_sub_C]
  set w : L' := AdjoinRoot.root _
  have hw : w ^ ℓ = algebraMap L L' z := by
    have := AdjoinRoot.eval₂_root (X ^ ℓ - C (z : L))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    rw [AdjoinRoot.algebraMap_eq]
    exact this
  have hθ' : IsIntegral (MvPolynomial (Fin m) ℚ) (algebraMap L L' θ) := hθ.algebraMap
  have hw_int : IsIntegral (MvPolynomial (Fin m) ℚ) w :=
    IsIntegral.of_pow hℓ.pos (hw ▸ z.2.algebraMap)
  set S' := Algebra.adjoin (MvPolynomial (Fin m) ℚ) {algebraMap L L' θ, w}
  have hS'int : ∀ x ∈ S', IsIntegral (MvPolynomial (Fin m) ℚ) x := fun x hx =>
    Algebra.adjoin_le (S := integralClosure (MvPolynomial (Fin m) ℚ) L')
      (by rintro _ (rfl | rfl); exacts [hθ', hw_int]) hx
  obtain ⟨θ', hθ'S, hgen'⟩ :=
    exists_mem_adjoin_eq_top S' (adjoin_adjoin_algebraMap_root_eq_top hgen _)
  have hθ'int := hS'int θ' hθ'S
  obtain ⟨Δ', hΔ'0, hΔ'⟩ := exists_mul_mem_adjoin_of_isIntegral hθ'int hgen'
  refine ⟨minpoly (MvPolynomial (Fin m) ℚ) θ', Δ', hΔ'0, ?_, ?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions' _ hθ'int]
    exact minpoly.irreducible (.of_finite _ θ')
  intro q hq hq' hirr hirr' τ hτA hτθ c hc
  have := Fact.mk hirr
  have := Fact.mk hirr'
  obtain ⟨τ', hτ'A, hτ'θ⟩ := exists_specialization hθ'int hΔ' hq'
    (eval₂_specAt_root_eq_zero (minpoly _ θ') q)
  obtain ⟨σ, hσ⟩ := exists_algHom_comp_eq_of_specialization hθ hΔ hq τ hτA hτθ τ' hτ'A
  have hγ : τ' ⟨w, hw_int⟩ ^ ℓ = σ c ^ ℓ := by
    rw [← map_pow σ, hc, hσ, ← map_pow τ']
    exact congrArg τ' (Subtype.ext (by simp [hw]))
  set E := IntermediateField.adjoin σ.fieldRange {τ' ⟨w, hw_int⟩}
  have hrootE : AdjoinRoot.root _ ∈ E := hτ'θ ▸
    mem_adjoin_of_mem_adjoin_pair τ' hτ'A σ.fieldRange hθ' hw_int ⟨_, hσ ⟨θ, hθ⟩⟩ hθ'S hθ'int
  have h := finrank_le_of_adjoin_fieldRange_eq_top σ hℓ.two_le hγ
    (intermediateField_eq_top_of_root_mem E hrootE)
  rw [finrank_adjoinRoot_map_eval hθ'int hgen' q, hfinL', finrank_adjoinRoot_map_eval hθ hgen q]
    at h
  exact absurd h (not_le.2 (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hℓ.pos one_pos)
    Module.finrank_pos))

end Fields

/-- The statement of `exists_specialization_ne_pow` (Report 3, proof of Lemma 3.1, HIT step). -/
theorem exists_specialization_ne_pow_aux (hHIT : HilbertIrreducibility) (R : Type) [CommRing R]
    [IsDomain R] [Algebra ℚ R] [Algebra.FiniteType ℚ R] :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ₀ ≤ ℓ → ∀ Z : Finset R,
      (∀ z ∈ Z, ∀ y : FractionRing R, y ^ ℓ ≠ algebraMap R (FractionRing R) z) →
      ∃ (k : Type) (_ : Field k) (_ : NumberField k) (τ : R →+* k),
        (∀ z ∈ Z, ∀ y : k, y ^ ℓ ≠ τ z) ∧ ∀ ζ : k, ζ ^ ℓ = 1 → ζ = 1 := by
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg ℚ R
  let : Algebra (MvPolynomial (Fin s) ℚ) R := g.toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin s) ℚ) R :=
    IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℚ) R := ⟨hgint⟩
  have : Algebra.FiniteType (MvPolynomial (Fin s) ℚ) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ R
  have : Module.Finite (MvPolynomial (Fin s) ℚ) R := Algebra.IsIntegral.finite
  have : FaithfulSMul (MvPolynomial (Fin s) ℚ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hginj
  let := FractionRing.liftAlgebra (MvPolynomial (Fin s) ℚ) (FractionRing R)
  have hint : ∀ r : R, IsIntegral (MvPolynomial (Fin s) ℚ) (algebraMap R (FractionRing R) r) :=
    fun r => (Algebra.IsIntegral.isIntegral r).algebraMap
  obtain ⟨θ, hθS, hgen⟩ := exists_mem_adjoin_eq_top
    (integralClosure (MvPolynomial (Fin s) ℚ) (FractionRing R)) adjoin_integralClosure_eq_top
  have hθ : IsIntegral (MvPolynomial (Fin s) ℚ) θ := hθS
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_mul_mem_adjoin_of_isIntegral hθ hgen
  have hθirr : Irreducible ((minpoly (MvPolynomial (Fin s) ℚ) θ).map
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) ℚ)))) := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' _ hθ]
    exact minpoly.irreducible (.of_finite _ θ)
  refine ⟨Module.finrank (FractionRing (MvPolynomial (Fin s) ℚ)) (FractionRing R) + 2,
    fun ℓ hℓ hℓ₀ Z hZ => ?_⟩
  let ιR := (algebraMap R (FractionRing R)).codRestrict
    (integralClosure (MvPolynomial (Fin s) ℚ) (FractionRing R)) hint
  choose pz gz hgz0 hpzirr hpz using
    fun z (hz : z ∈ Z) => exists_poly_not_pow hθ hgen hΔ hℓ (ιR z) (hZ z hz)
  obtain ⟨q, hqΔ, hqgz, hirr, hirrz⟩ :=
    exists_eval_ne_zero_forall_irreducible hHIT Z hθirr hΔ0 pz gz hgz0 hpzirr
  have := Fact.mk hirr
  have : FiniteDimensional ℚ (AdjoinRoot ((minpoly _ θ).map (MvPolynomial.eval q))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨τ, hτA, hτθ⟩ := exists_specialization hθ hΔ hqΔ
    (eval₂_specAt_root_eq_zero (minpoly _ θ) q)
  refine ⟨AdjoinRoot ((minpoly _ θ).map (MvPolynomial.eval q)), inferInstance,
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }, τ.comp ιR,
    fun z hz y hy => hpz z hz q hqΔ (hqgz z hz) hirr (hirrz z hz) τ hτA hτθ y hy, ?_⟩
  have hk := finrank_adjoinRoot_map_eval hθ hgen q
  exact eq_one_of_pow_eq_one hℓ (by omega)

end BlockCountsUnitEquation
