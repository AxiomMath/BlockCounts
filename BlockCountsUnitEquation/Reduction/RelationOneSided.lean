/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Reduction.RelationSpecialize
public import BlockCountsUnitEquation.Reduction.Splitting
public import BlockCountsUnitEquation.ReducedNorm.DetExpansion
public import BlockCountsUnitEquation.Defs.Reduction
public import BlockCountsUnitEquation.Reduction.RelationWordLength
public import BlockCountsUnitEquation.Reduction.RelationOneSidedAux

/-!
# Proposition 3.2 for solutions whose left side has the fewer blocks

Fix a splitting `ρ : D → M_d(E)` computing `Nrd` in which every letter `s ∈ F` is diagonal,
`ρ s = P_s diag(μ_s) P_s⁻¹`, and a specialization `τ : R → k` of a subalgebra `R ⊆ E` that contains
the minors of the transition matrices `P_s⁻¹ P_{s'}` and `P_s⁻¹ ρ(a' a) P_{s'}`, with lattice
coordinates `φ` on a group `Λ ≤ Rˣ` containing the eigenvalues `μ_{s i}` (`s ∈ F`), the reduced
norms of the letters of `G` and `Nrd(b b')`, comparing heights with lattice norms. For every
solution `(f, g)` with `B_F(f) ≤ B_G(g)`, expanding `det (1 − ρ(a' a) ρ(f)) = Nrd(b b') Nrd(g)`
(3.5) and taking the smallest vanishing subsum containing `1` gives the minimal relation
(3.1)–(3.3) with `B = B_F(f)`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height Matrix Algebra.IsCentralSimple Module RelationOneSided

variable {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- Two elements of a commutative group with equal `n`-th powers (`0 < n`) have the same image
under a homomorphism whose kernel is the torsion subgroup. -/
theorem map_eq_of_pow_eq_of_ker_eq_torsion {Γ N : Type*} [CommGroup Γ] [Group N] (χ : Γ →* N)
    (hχ : χ.ker = CommGroup.torsion Γ) {x y : Γ} {n : ℕ} (hn : 0 < n) (h : x ^ n = y ^ n) :
    χ x = χ y := by
  have : x / y ∈ CommGroup.torsion Γ := by
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn, by rw [div_pow, div_eq_one, h]⟩
  rwa [← hχ, MonoidHom.mem_ker, map_div, div_eq_one] at this

set_option maxHeartbeats 400000 in
-- The proof is one long construction (the expansion, its specialization, the minimal subsum and
-- the two lower bounds share the same data), which needs twice the default heartbeats.
/-- Let `ρ` be a splitting computing `Nrd` in which every letter of `F` is diagonal,
`ρ s = P s * diagonal (μ s) * (P s)⁻¹`, and let `τ : R →+* k` specialize a subalgebra `R`
containing the minors of the transition matrices, with lattice coordinates `φ` on `Λ` comparable to
heights. Then there is `C` such that every solution `p` with `blockCount F p.1 ≤ blockCount G p.2`
gives a minimal vanishing sum `∑ i, c i * z i = 0` with `z 0 = 1`, each `z i` a product of distinct
`S`-units `y ν`, at most `2 + d * (d.choose (d / 2)) ^ B` terms and at most `d * B + 1` units,
where `d = degree K D` and `B = blockCount F p.1`, coefficient heights at most `C * (1 + B)`, and
`solutionLength F G p ≤ C * (1 + logHeight z)`. -/
theorem exists_minimalRelation_of_blockCount_le {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b')
    (hFG : ∃ C : ℝ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      (wordLength (G : Set D) p.2 : ℝ) ≤ C * (1 + wordLength (F : Set D) p.1))
    (hGF : ∃ C : ℝ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      (wordLength (F : Set D) p.1 : ℝ) ≤ C * (1 + wordLength (G : Set D) p.2))
    {E : Type} [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (ρ : D →ₐ[K] Matrix (Fin (degree K D)) (Fin (degree K D)) E)
    (hρ : ∀ z, algebraMap K E (reducedNormOf K D z) = (ρ z).det)
    (P : D → Matrix (Fin (degree K D)) (Fin (degree K D)) E) (μ : D → Fin (degree K D) → E)
    (hdiag : ∀ s ∈ F, IsUnit (P s).det ∧ ρ s = P s * diagonal (μ s) * (P s)⁻¹)
    (R : Subalgebra ℚ E) {k : Type} [Field k] [NumberField k] (τ : R →+* k)
    (Λ : Subgroup Rˣ) {bℓ : ℕ} (φ : Λ →* Multiplicative (Fin bℓ → ℤ))
    (hker : φ.ker = CommGroup.torsion Λ) (hsurj : Function.Surjective φ) {Cφ : ℝ}
    (hcomp : ∀ x : Λ,
      logHeight₁ (τ ((x : Rˣ) : R)) ≤ Cφ * ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ∧
      ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ≤ Cφ * logHeight₁ (τ ((x : Rˣ) : R)))
    (S : Finset (FinitePlace k)) (hS : ∀ x : Λ, IsSUnit S (τ ((x : Rˣ) : R)))
    (hμ : ∀ s ∈ F, ∀ i, ∃ x ∈ Λ, ((x : Rˣ) : E) = μ s i)
    (hG : ∀ s ∈ G, ∃ x ∈ Λ, ((x : Rˣ) : E) = algebraMap K E (reducedNormOf K D s))
    (hbb : ∃ x ∈ Λ, ((x : Rˣ) : E) = algebraMap K E (reducedNormOf K D (b * b')))
    (hY : ∀ j, ∀ s ∈ F, ∀ s' ∈ F, ∀ I J,
      exteriorMatrix j ((P s)⁻¹ * P s') I J ∈ R ∧
        exteriorMatrix j ((P s)⁻¹ * ρ (a' * a) * P s') I J ∈ R) :
    ∃ C : ℝ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      blockCount (F : Set D) p.1 ≤ blockCount (G : Set D) p.2 →
      ∃ (m t : ℕ) (c z : Fin (m + 1) → k) (y : Fin t → k) (e : Fin (m + 1) → Fin t → ℕ),
        IsMinimalVanishingSum (fun i ↦ c i * z i) ∧ z 0 = 1 ∧
        (∀ i, z i = ∏ ν, y ν ^ e i ν) ∧ (∀ i ν, e i ν ≤ 1) ∧ (∀ ν, IsSUnit S (y ν)) ∧
        m + 1 ≤ 2 + degree K D * (degree K D).choose (degree K D / 2) ^
          blockCount (F : Set D) p.1 ∧
        t ≤ degree K D * blockCount (F : Set D) p.1 + 1 ∧
        (∀ i, logHeight₁ (c i) ≤ C * (1 + blockCount (F : Set D) p.1)) ∧
        (solutionLength (F : Set D) G p : ℝ) ≤ C * (1 + logHeight z) := by
  classical
  have hd : 0 < degree K D := degree_pos K D
  have hEK : 0 < finrank K E := Module.finrank_pos
  let ιR : Λ →* R := (Units.coeHom R).comp Λ.subtype
  let ιE : Λ →* E := (R.val : R →* E).comp ιR
  let θ : Λ →* k := (τ : R →* k).comp ιR
  have hμ' : ∀ s : D, ∀ i : Fin (degree K D), ∃ x : Λ, s ∈ F → ιE x = μ s i := fun s i ↦
    if hs : s ∈ F then let ⟨x, hx, hxe⟩ := hμ s hs i; ⟨⟨x, hx⟩, fun _ ↦ hxe⟩
    else ⟨1, fun h ↦ absurd h hs⟩
  choose μx hμx using hμ'
  have hG' : ∀ s : D, ∃ x : Λ, s ∈ G → ιE x = algebraMap K E (reducedNormOf K D s) := fun s ↦
    if hs : s ∈ G then let ⟨x, hx, hxe⟩ := hG s hs; ⟨⟨x, hx⟩, fun _ ↦ hxe⟩
    else ⟨1, fun h ↦ absurd h hs⟩
  choose νG hνG using hG'
  obtain ⟨xbb', hxbbmem, hxbb⟩ := hbb
  set xbb : Λ := ⟨xbb', hxbbmem⟩
  have hιxbb : ιE xbb = algebraMap K E (reducedNormOf K D (b * b')) := hxbb
  let Cρ := ρ (a' * a)
  let τE : E → k := fun x ↦ if h : x ∈ R then τ ⟨x, h⟩ else 0
  let X := Σ j : Fin (degree K D + 1), ({x // x ∈ F} × {x // x ∈ F}) × Bool ×
    ({t : Finset (Fin (degree K D)) // t.card = j} × {t : Finset (Fin (degree K D)) // t.card = j})
  let gX : X → k := fun x ↦ τE (exteriorMatrix x.1
    (if x.2.2.1 then (P x.2.1.1)⁻¹ * Cρ * P x.2.1.2 else (P x.2.1.1)⁻¹ * P x.2.1.2)
    x.2.2.2.1 x.2.2.2.2)
  obtain ⟨CA, hCA⟩ := exists_logHeight₁_list_prod_le (Finset.univ.image gX)
  let κ : K →* E := (algebraMap K E).toMonoidHom
  obtain ⟨cG, hcG, hcGw⟩ := exists_pos_mul_le_latticeNorm hdat.expanding_right φ hker ιE κ
    (algebraMap K E).injective
    νG one_pos one_pos (fun s hs ↦ by rw [pow_one, pow_one, hνG s hs]; rfl)
  let ψ : Λ →* Kˣ := (Units.map (Algebra.norm K : E →* K)).comp
    ((Units.map (R.val : R →* E)).comp Λ.subtype)
  let ψ' : Λ →* ψ.range := ψ.rangeRestrict
  obtain ⟨b'', χ', hχ'⟩ := exists_monoidHom_ker_eq_torsion_of_surjective φ hker hsurj ψ'
    ψ.rangeRestrict_surjective
  obtain ⟨Mχ, hMχ⟩ := exists_latticeNorm_hom_le φ hker hsurj (χ'.comp ψ')
  let ιK : ψ.range →* K := (Units.coeHom K).comp ψ.range.subtype
  have hιK : Function.Injective ιK := fun x y h ↦ Subtype.ext (Units.ext h)
  have hιKψ : ∀ x : Λ, ιK (ψ' x) = Algebra.norm K (ιE x) := fun _ ↦ rfl
  let i0 : Fin (degree K D) := ⟨0, hd⟩
  let νF : D → ψ.range := fun s ↦ ψ' (μx s i0)
  have hnorm : ∀ s ∈ F, ∀ i, ιK (ψ' (μx s i)) ^ degree K D =
      reducedNormOf K D s ^ finrank K E := fun s hs i ↦ by
    rw [hιKψ, hμx s i hs]
    exact algebraNorm_pow_degree_eq ρ hρ (hdiag s hs).1 (hdiag s hs).2 i
  obtain ⟨cF, hcF, hcFw⟩ := exists_pos_mul_le_latticeNorm hdat.expanding_left χ' hχ' ιK
    (MonoidHom.id K) Function.injective_id νF hd hEK (fun s hs ↦ hnorm s hs i0)
  have hχeq : ∀ s ∈ F, ∀ i, χ' (ψ' (μx s i)) = χ' (νF s) := fun s hs i ↦
    map_eq_of_pow_eq_of_ker_eq_torsion χ' hχ' hd
      (hιK (by rw [map_pow, map_pow, hnorm s hs i, hnorm s hs i0]))
  obtain ⟨CGF, hCGF⟩ := hGF
  obtain ⟨CFG, hCFG⟩ := hFG
  set H₀ : ℝ := logHeight₁ (θ xbb⁻¹)
  have hH₀ : 0 ≤ H₀ := zero_le_logHeight₁ _
  set Cφ' : ℝ := max Cφ 0
  set M' : ℝ := max Mχ 0
  set C1 : ℝ := max CGF 0
  set C2 : ℝ := max CFG 0
  set CA' : ℝ := max CA 0
  have hCφ' : 0 ≤ Cφ' := le_max_right _ _
  have hM' : 0 ≤ M' := le_max_right _ _
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hC2 : 0 ≤ C2 := le_max_right _ _
  have hCA' : 0 ≤ CA' := le_max_right _ _
  set α : ℝ := Cφ' / cG
  set β : ℝ := M' * Cφ' / cF
  have hα : 0 ≤ α := div_nonneg hCφ' hcG.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hM' hCφ') hcF.le
  set K₁ : ℝ := C1 + (1 + C1) * α * (1 + H₀)
  set K₂ : ℝ := C2 + (1 + C2) * β
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hφθ : ∀ x : Λ, ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ≤ Cφ' * logHeight₁ (θ x) :=
    fun x ↦ (hcomp x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_logHeight₁ _))
  refine ⟨CA' + K₁ + K₂, fun p hp _ ↦ ?_⟩
  obtain ⟨hf, hg, heq⟩ := id hp
  obtain ⟨w, hw, hlen⟩ := exists_isBlockExpression_blockCount hf
  have hBpos : 0 < w.length :=
    hlen ▸ blockCount_pos hf (one_notMem_closure_of_isExpanding hdat.expanding_left)
  rw [← hlen]
  let s : Fin w.length → D := fun ν ↦ (w[ν.1]).1
  let ee : Fin w.length → ℕ := fun ν ↦ (w[ν.1]).2
  have hsF : ∀ ν, s ν ∈ F := fun ν ↦ (hw.1 _ (List.getElem_mem _)).1
  obtain ⟨wg, hwg, hlg⟩ := exists_isBlockExpression_wordLength hg
  set xg : Λ := (wg.map fun r ↦ νG r.1 ^ r.2).prod
  have hιxg : ιE xg = algebraMap K E (reducedNormOf K D p.2) :=
    map_list_prod_pow_eq_of_isBlockExpression ιE (κ.comp (reducedNormOf K D)) νG
      (fun s hs ↦ hνG s hs) hwg
  have hρf : ρ p.1 =
      (List.ofFn fun ν ↦ (P (s ν) * diagonal (μ (s ν)) * (P (s ν))⁻¹) ^ ee ν).prod := by
    have h := map_eq_of_isBlockExpression (ρ : D →* Matrix (Fin (degree K D)) (Fin (degree K D)) E)
      hw
    simp only [MonoidHom.coe_ofClass] at h
    rw [h, ← List.ofFn_getElem_eq_map]
    exact congrArg List.prod (congrArg List.ofFn (funext fun ν ↦
      congrArg (· ^ ee ν) (hdiag _ (hsF ν)).2))
  have hE : 1 + ∑ j : Fin (degree K D), ∑ I : Fin w.length →
      {t : Finset (Fin (degree K D)) // t.card = j + 1},
      expansionCoeff (j + 1) Cρ (fun ν ↦ P (s ν)) I *
        expansionMonomial (j + 1) (fun ν ↦ μ (s ν)) ee I = ιE xbb * ιE xg := by
    rw [← det_one_sub_mul_prod_eq_one_add_sum hBpos Cρ (fun ν ↦ P (s ν))
      (fun ν ↦ (hdiag _ (hsF ν)).1) (fun ν ↦ μ (s ν)) ee, ← hρf, hιxg, hιxbb,
      ← (algebraMap K E).map_mul,
      ← reducedNormOf_one_sub_mul_eq K hdat.a'_ne_zero heq, hρ, map_sub, map_one, map_mul]
  have hmem : ∀ (j : Fin (degree K D))
      (I : Fin w.length → {t : Finset (Fin (degree K D)) // t.card = j + 1}) (ν : Fin w.length),
      exteriorMatrix (j + 1) (transitionMatrix Cρ (fun ν ↦ P (s ν)) ν) (I ν)
        (I (finRotate _ ν)) ∈ R := by
    intro j I ν
    unfold transitionMatrix
    split_ifs
    · exact (hY _ _ (hsF ν) _ (hsF _) _ _).2
    · exact (hY _ _ (hsF ν) _ (hsF _) _ _).1
  let mR : (j : Fin (degree K D)) →
      (Fin w.length → {t : Finset (Fin (degree K D)) // t.card = j + 1}) → Fin w.length → R :=
    fun j I ν ↦ ⟨_, hmem j I ν⟩
  let cR : (j : Fin (degree K D)) →
      (Fin w.length → {t : Finset (Fin (degree K D)) // t.card = j + 1}) → R :=
    fun j I ↦ (-1) ^ ((j : ℕ) + 1) * ∏ ν, mR j I ν
  have hcR : ∀ j I, R.val (cR j I) = expansionCoeff (j + 1) Cρ (fun ν ↦ P (s ν)) I := by
    intro j I
    simp only [cR, mR, map_mul, map_pow, map_neg, map_one, map_prod, expansionCoeff]
    rfl
  let xI : (j : Fin (degree K D)) →
      (Fin w.length → {t : Finset (Fin (degree K D)) // t.card = j + 1}) → Λ :=
    fun j I ↦ ∏ ν, ∏ i ∈ (I ν).1, μx (s ν) i ^ ee ν
  have hxI : ∀ j I, ιE (xI j I) = expansionMonomial (j + 1) (fun ν ↦ μ (s ν)) ee I := by
    intro j I
    simp only [xI, map_prod, map_pow, expansionMonomial, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun i _ ↦ by
      rw [hμx _ _ (hsF ν)]
  have hR : 1 + ∑ j, ∑ I, cR j I * ιR (xI j I) - ιR (xbb * xg) = 0 := by
    apply Subtype.val_injective
    change R.val (1 + ∑ j, ∑ I, cR j I * ιR (xI j I) - ιR (xbb * xg)) = R.val 0
    rw [map_zero, map_sub, map_add, map_one, map_sum]
    simp_rw [map_sum, map_mul, hcR]
    change 1 + ∑ j : Fin (degree K D), ∑ I,
      expansionCoeff (j + 1) Cρ (fun ν ↦ P (s ν)) I * ιE (xI j I) - ιE (xbb * xg) = 0
    simp_rw [hxI]
    rw [map_mul, ← hE, sub_self]
  have hθxI : ∀ j I, θ (xI j I) = ∏ ν, ∏ i ∈ (I ν).1, θ (μx (s ν) i ^ ee ν) := fun j I ↦ by
    simp only [xI, map_prod]
  have hk : 1 + ∑ j, ∑ I, τ (cR j I) * ∏ ν, ∏ i ∈ (I ν).1, θ (μx (s ν) i ^ ee ν) -
      θ (xbb * xg) = 0 := by
    simp_rw [← hθxI]
    have h := congrArg τ hR
    rw [map_zero, map_sub, map_add, map_one, map_sum] at h
    simp_rw [map_sum, map_mul] at h
    rw [map_mul θ]
    exact h
  obtain ⟨m, c', z, y', e, hmin, hz0, hz, he, hy', hm, hc', i₁, hi₁⟩ :=
    exists_minimalRelation_of_add_sum_sub_eq_zero (fun ν i ↦ θ (μx (s ν) i ^ ee ν))
      (θ (xbb * xg)) (fun j I ↦ τ (cR j I)) hk
  refine ⟨m, degree K D * w.length + 1, c', z, y', e, hmin, hz0, hz, he, ?_, hm, le_rfl, ?_, ?_⟩
  · intro ν
    rcases hy' ν with h | ⟨ν', i, h⟩ <;> rw [h]
    · exact hS (xbb * xg)
    · exact hS (μx (s ν') i ^ ee ν')
  · have hcoef : ∀ j I, logHeight₁ (τ (cR j I)) ≤ CA' * w.length := by
      intro j I
      have hmemA : ∀ ν, τ (mR j I ν) ∈ Finset.univ.image gX := by
        intro ν
        refine Finset.mem_image.2 ⟨⟨⟨(j : ℕ) + 1, by omega⟩,
          (⟨s ν, hsF ν⟩, ⟨s (finRotate _ ν), hsF _⟩), decide ((ν : ℕ) + 1 = w.length), I ν,
          I (finRotate _ ν)⟩, Finset.mem_univ _, ?_⟩
        have hT : (if decide ((ν : ℕ) + 1 = w.length) = true then
            (P (s ν))⁻¹ * Cρ * P (s (finRotate _ ν)) else (P (s ν))⁻¹ * P (s (finRotate _ ν))) =
            transitionMatrix Cρ (fun ν ↦ P (s ν)) ν := by
          simp only [transitionMatrix, decide_eq_true_eq]
        change τE (exteriorMatrix ((j : ℕ) + 1) (if decide ((ν : ℕ) + 1 = w.length) = true then
            (P (s ν))⁻¹ * Cρ * P (s (finRotate _ ν)) else (P (s ν))⁻¹ * P (s (finRotate _ ν)))
            (I ν) (I (finRotate _ ν))) = τ (mR j I ν)
        rw [hT]
        simp only [τE, hmem j I ν, ↓reduceDIte]
        rfl
      have h1 : logHeight₁ (τ (cR j I)) ≤ logHeight₁ (∏ ν, τ (mR j I ν)) := by
        simp only [cR, map_mul, map_pow, map_neg, map_one, map_prod]
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow, logHeight₁_neg, logHeight₁_one, mul_zero, zero_add]
      have h2 := hCA (List.ofFn fun ν ↦ τ (mR j I ν)) (by
        intro x hx
        obtain ⟨ν, rfl⟩ := List.mem_ofFn.1 hx
        exact hmemA ν)
      rw [List.prod_ofFn, List.length_ofFn] at h2
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
    intro i
    have hci : logHeight₁ (c' i) ≤ CA' * w.length := by
      rcases hc' i with h | h | ⟨j, I, h⟩ <;> rw [h]
      · rw [logHeight₁_one]
        positivity
      · rw [logHeight₁_neg, logHeight₁_one]
        positivity
      · exact hcoef j I
    have hB0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have : CA' * w.length ≤ (CA' + K₁ + K₂) * (1 + w.length) :=
      mul_le_mul (by linarith) (by linarith) hB0 (by linarith)
    linarith
  · have hHz : 0 ≤ logHeight z := logHeight_nonneg z
    have hzi := logHeight₁_le_logHeight_of_eq_one z hz0 i₁
    have hsol : (solutionLength (F : Set D) G p : ℝ) =
        wordLength (F : Set D) p.1 + wordLength (G : Set D) p.2 := by
      simp [solutionLength]
    have hℓF0 : (0 : ℝ) ≤ wordLength (F : Set D) p.1 := Nat.cast_nonneg _
    have hℓG0 : (0 : ℝ) ≤ wordLength (G : Set D) p.2 := Nat.cast_nonneg _
    have hK₁z : K₁ * (1 + logHeight z) ≤ (CA' + K₁ + K₂) * (1 + logHeight z) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hK₂z : K₂ * (1 + logHeight z) ≤ (CA' + K₁ + K₂) * (1 + logHeight z) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rcases hi₁ with hu | ⟨j, I, hx⟩
    · have hlow := hcGw p.2 wg hwg
      rw [hlg] at hlow
      have hxg' : θ xg = θ (xbb * xg) * θ xbb⁻¹ := by
        rw [← map_mul, mul_comm xbb, mul_inv_cancel_right]
      have hhxg : logHeight₁ (θ xg) ≤ logHeight z + H₀ := by
        rw [hxg', ← hu]
        exact (logHeight₁_mul_le _ _).trans (by linarith)
      have hG1 : cG * (wordLength (G : Set D) p.2 : ℝ) ≤ Cφ' * (logHeight z + H₀) :=
        hlow.trans ((hφθ xg).trans (mul_le_mul_of_nonneg_left hhxg hCφ'))
      have hG2 : (wordLength (G : Set D) p.2 : ℝ) ≤ α * (logHeight z + H₀) := by
        simp only [α]
        rw [div_mul_eq_mul_div, le_div_iff₀ hcG]
        linarith
      have hF1 : (wordLength (F : Set D) p.1 : ℝ) ≤ C1 * (1 + wordLength (G : Set D) p.2) :=
        (hCGF p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      rw [hsol]
      exact (add_le_mul_one_add_of_le hC1 hα hHz hH₀ hF1 hG2).trans hK₁z
    · have hzx : z i₁ = θ (xI j I) := by rw [hx, hθxI]
      have hX0 : (w.map fun r ↦ νF r.1 ^ r.2).prod = ∏ ν, νF (s ν) ^ ee ν := by
        rw [← List.prod_ofFn, List.ofFn_getElem_eq_map w (fun r ↦ νF r.1 ^ r.2)]
      have hχx : (χ'.comp ψ') (xI j I) =
          χ' ((w.map fun r ↦ νF r.1 ^ r.2).prod ^ ((j : ℕ) + 1)) := by
        rw [hX0, MonoidHom.comp_apply]
        simp only [xI, map_prod, map_pow]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ν _ ↦ ?_
        rw [Finset.prod_congr rfl fun i _ ↦ by rw [hχeq _ (hsF ν) i], Finset.prod_const, (I ν).2]
      have hn1 := hcFw p.1 w hw
      have hn2 := latticeNorm_pow χ' (w.map fun r ↦ νF r.1 ^ r.2).prod ((j : ℕ) + 1)
      have hn3 := hMχ (xI j I)
      rw [hχx, hn2] at hn3
      have hn4 := hφθ (xI j I)
      rw [← hzx] at hn4
      have hwl : (wordLength (F : Set D) p.1 : ℝ) ≤ ((w.map Prod.snd).sum : ℝ) := by
        exact_mod_cast wordLength_le_of_isBlockExpression hw
      have hnorm0 : (0 : ℝ) ≤
          ∑ i, |((Multiplicative.toAdd (χ' (w.map fun r ↦ νF r.1 ^ r.2).prod) i : ℤ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hφ0 : (0 : ℝ) ≤ ∑ i, |((Multiplicative.toAdd (φ (xI j I)) i : ℤ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hj1 : (1 : ℝ) ≤ ((j : ℕ) + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
      have hF1 : cF * (wordLength (F : Set D) p.1 : ℝ) ≤ M' * Cφ' * logHeight z := by
        have a1 : cF * (wordLength (F : Set D) p.1 : ℝ) ≤
            ∑ i, |((Multiplicative.toAdd (χ' (w.map fun r ↦ νF r.1 ^ r.2).prod) i : ℤ) : ℝ)| :=
          (mul_le_mul_of_nonneg_left hwl hcF.le).trans hn1
        have a2 : ∑ i, |((Multiplicative.toAdd (χ' (w.map fun r ↦ νF r.1 ^ r.2).prod) i : ℤ) : ℝ)| ≤
            M' * ∑ i, |((Multiplicative.toAdd (φ (xI j I)) i : ℤ) : ℝ)| := by
          refine le_trans ?_ (hn3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hφ0))
          exact le_mul_of_one_le_left hnorm0 hj1
        have a3 : M' * ∑ i, |((Multiplicative.toAdd (φ (xI j I)) i : ℤ) : ℝ)| ≤
            M' * (Cφ' * logHeight z) :=
          mul_le_mul_of_nonneg_left (hn4.trans (mul_le_mul_of_nonneg_left hzi hCφ')) hM'
        linarith
      have hF2 : (wordLength (F : Set D) p.1 : ℝ) ≤ β * (logHeight z + 0) := by
        simp only [β]
        rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ hcF]
        linarith
      have hG1 : (wordLength (G : Set D) p.2 : ℝ) ≤ C2 * (1 + wordLength (F : Set D) p.1) :=
        (hCFG p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      have key := add_le_mul_one_add_of_le hC2 hβ hHz le_rfl hG1 hF2
      rw [add_zero, mul_one] at key
      rw [hsol, add_comm]
      exact key.trans hK₂z

end BlockCountsUnitEquation
