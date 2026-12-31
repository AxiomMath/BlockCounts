/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Reduction
public import BlockCountsUnitEquation.Defs.Specialization
public import BlockCountsUnitEquation.Reduction.Splitting
public import BlockCountsUnitEquation.Reduction.LengthComparison
public import BlockCountsUnitEquation.Reduction.Heights
public import BlockCountsUnitEquation.ReducedNorm.DetExpansion
public import BlockCountsUnitEquation.Reduction.RelationWordLength
public import BlockCountsUnitEquation.Reduction.RelationOneSided

/-!
# From blocks to a minimal sum of units (Report 3, Proposition 3.2)

Given height-comparing specializations (`HasHeightSpecializations K`: the identity over a number
field, Lemma 3.1 in general), every solution of the unit equation gives a minimal relation of
`S`-units in a fixed number field, with `m ≤ 2 + d q_d ^ B` terms, `t ≤ d B + 1` variables,
coefficient heights `≪ 1 + B` and `n ≪ 1 + h([z])`. Along the way, the two word lengths of a
solution are comparable: `ℓ_G(g) ≪ 1 + ℓ_F(f)`.

The smallest vanishing subsum containing a given nonzero term is minimal.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Module Matrix Algebra.IsCentralSimple

/-- A vanishing finite sum with a nonzero term `a i₀` has a minimal vanishing subfamily containing
`i₀`. -/
theorem exists_isMinimalVanishingSum_subfamily {M ι : Type*} [AddCommGroup M] [Fintype ι]
    (a : ι → M) (ha : ∑ i, a i = 0) {i₀ : ι} (hi₀ : a i₀ ≠ 0) :
    ∃ s : Finset ι, i₀ ∈ s ∧ IsMinimalVanishingSum fun i : s ↦ a i :=
  exists_minimal_vanishing_subfamily a ha hi₀

variable (K D : Type) [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- **Comparing the two sides.** For an expanding datum, `ℓ_G(g) ≤ C (1 + ℓ_F(f))` for every
solution `(f, g)`. -/
theorem exists_wordLength_right_le (hK : HasHeightSpecializations K) {F G : Finset D}
    {a a' b b' : D} (hdat : IsBlockDatum K F G a a' b b') :
    ∃ C : ℝ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      (wordLength (G : Set D) p.2 : ℝ) ≤ C * (1 + wordLength (F : Set D) p.1) :=
  exists_wordLength_right_le_aux hK hdat

/-- **Prop 3.2, first sentence** (any spelling). For an expanding datum, every block expression
`w` of the left side `f` of a solution has total exponent `≤ C (1 + n(f, g))`; with
`exists_wordLength_right_le` (and the datum with the sides swapped, for `g`) this gives that `n` is
comparable to one plus the length of any spelling of either side. -/
theorem exists_blockExpression_length_le {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') :
    ∃ C : ℝ, ∀ p ∈ solutionSet (F : Set D) G a a' b b', ∀ w : List (D × ℕ),
      IsBlockExpression (F : Set D) p.1 w →
        ((w.map Prod.snd).sum : ℝ) ≤ C * (1 + solutionLength (F : Set D) G p) := by
  obtain ⟨C, hC0, hC⟩ := exists_blockExpression_length_le_wordLength_of_zero_notMem (K := K)
    hdat.expanding_left hdat.zero_notMem_left
  refine ⟨C, fun p _ w hw ↦ (hC _ w hw).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  simp only [solutionLength, Nat.cast_add]
  have : (0 : ℝ) ≤ wordLength (G : Set D) p.2 := Nat.cast_nonneg _
  linarith

/-- The minors of `(P s)⁻¹ * P s'` and of `(P s)⁻¹ * A * P s'`, of every size and for all
`s, s' ∈ L`, lie in one finite set. -/
theorem exists_finset_exteriorMatrix_mem {ι E : Type*} [CommRing E] {n : ℕ}
    (P : ι → Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin n) E) (L : Finset ι) :
    ∃ Y : Finset E, ∀ j, ∀ s ∈ L, ∀ s' ∈ L, ∀ I J,
      exteriorMatrix j ((P s)⁻¹ * P s') I J ∈ Y ∧
        exteriorMatrix j ((P s)⁻¹ * A * P s') I J ∈ Y := by
  classical
  refine ⟨(Finset.range (n + 1)).biUnion fun j ↦ (L ×ˢ L).biUnion fun ss ↦
    ((Finset.univ : Finset ({s : Finset (Fin n) // s.card = j} ×
        {s : Finset (Fin n) // s.card = j})).image fun IJ ↦
      exteriorMatrix j ((P ss.1)⁻¹ * P ss.2) IJ.1 IJ.2) ∪
    ((Finset.univ : Finset ({s : Finset (Fin n) // s.card = j} ×
        {s : Finset (Fin n) // s.card = j})).image fun IJ ↦
      exteriorMatrix j ((P ss.1)⁻¹ * A * P ss.2) IJ.1 IJ.2), fun j s hs s' hs' I J ↦ ?_⟩
  have hj : j < n + 1 := by
    have := I.1.card_le_univ
    rw [I.2, Fintype.card_fin] at this
    omega
  exact ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_biUnion.2
      ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(I, J), Finset.mem_univ _, rfl⟩)⟩⟩,
    Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_biUnion.2
      ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(I, J), Finset.mem_univ _, rfl⟩)⟩⟩⟩

/-- Nonzero values `μ s i` (for `s ∈ L`) and `N z` (for `z ∈ T`) all lie in one finite set of
nonzero elements. -/
theorem exists_finset_zero_notMem {ι κ E : Type*} [Zero E] {n : ℕ} (L : Finset ι)
    (μ : ι → Fin n → E) (hμ : ∀ s ∈ L, ∀ i, μ s i ≠ 0) (T : Finset κ) (N : κ → E)
    (hN : ∀ z ∈ T, N z ≠ 0) :
    ∃ X : Finset E, (0 : E) ∉ X ∧ (∀ s ∈ L, ∀ i, μ s i ∈ X) ∧ ∀ z ∈ T, N z ∈ X := by
  classical
  refine ⟨(L.biUnion fun s ↦ Finset.univ.image (μ s)) ∪ T.image N, fun h ↦ ?_,
    fun s hs i ↦ Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩),
    fun z hz ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem N hz)⟩
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact hμ s hs i hi
  · obtain ⟨z, hz, h⟩ := Finset.mem_image.1 h
    exact hN z hz h

/-- If `ρ` computes `Nrd` and diagonalizes `ρ s = P * diagonal μ * P⁻¹` for some `s ≠ 0`, then
every diagonal entry `μ i` is nonzero. -/
theorem diagonal_entry_ne_zero_of_ne_zero {E : Type*} [Field E] [Algebra K E] {n : ℕ}
    (ρ : D → Matrix (Fin n) (Fin n) E)
    (hρ : ∀ z, algebraMap K E (reducedNormOf K D z) = (ρ z).det) {s : D} (hs : s ≠ 0)
    {P : Matrix (Fin n) (Fin n) E} {μ : Fin n → E} (hP : ρ s = P * diagonal μ * P⁻¹)
    (i : Fin n) : μ i ≠ 0 := by
  intro h
  have h1 := hρ s
  rw [hP, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero,
    zero_mul] at h1
  exact reducedNormOf_ne_zero_of_ne_zero (K := K) hs
    ((map_eq_zero_iff _ (algebraMap K E).injective).1 h1)

/-- **Proposition 3.2** (reduction). Given height-comparing specializations for `K`, every
expanding datum with `[D : K] = d ^ 2` has the minimal relations (3.1)–(3.3). -/
theorem hasMinimalRelation (hK : HasHeightSpecializations K) {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) :
    HasMinimalRelation (F : Set D) G a a' b b' d := by
  classical
  obtain rfl : degree K D = d :=
    Nat.pow_left_injective (by norm_num) ((degree_sq_eq_finrank K D).trans hd)
  obtain ⟨C₁, hC₁⟩ := exists_wordLength_right_le K D hK hdat
  obtain ⟨C₂, hC₂⟩ := exists_wordLength_right_le K D hK hdat.swap
  obtain ⟨E, _, _, _, _, ρ, hρ, hdiag⟩ := exists_splitting_diagonalization K D (F ∪ G)
  choose! P μ hP using hdiag
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hne : ∀ s ∈ insert (a * a') (insert (b * b') (F ∪ G)), s ≠ 0 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact mul_ne_zero hdat.a_ne_zero hdat.a'_ne_zero
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact mul_ne_zero hdat.b_ne_zero hdat.b'_ne_zero
    rintro rfl
    rcases Finset.mem_union.1 hs with h | h
    exacts [hdat.zero_notMem_left h, hdat.zero_notMem_right h]
  have hFG : ∀ s ∈ F ∪ G, s ∈ insert (a * a') (insert (b * b') (F ∪ G)) := fun s hs ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
  have hμ0 : ∀ s ∈ F ∪ G, ∀ i, μ s i ≠ 0 := fun s hs ↦
    diagonal_entry_ne_zero_of_ne_zero K D ρ hρ (hne s (hFG s hs)) (hP s hs).2
  let N : D → E := fun z ↦ algebraMap K E (reducedNormOf K D z)
  obtain ⟨X, hX0, hμX, hNX⟩ := exists_finset_zero_notMem (F ∪ G) μ hμ0
    (insert (a * a') (insert (b * b') (F ∪ G))) N fun z hz ↦
      (map_ne_zero_iff _ (algebraMap K E).injective).2
        (reducedNormOf_ne_zero_of_ne_zero (hne z hz))
  obtain ⟨Y₁, hY₁⟩ := exists_finset_exteriorMatrix_mem P (ρ (a' * a)) F
  obtain ⟨Y₂, hY₂⟩ := exists_finset_exteriorMatrix_mem P (ρ (b' * b)) G
  obtain ⟨R, k, _, _, τ, Λ, bℓ, φ, Cφ, S, hYR, hXΛ, hker, hsurj, -, hcomp, hS⟩ :=
    exists_relationSpecialization hK E X (Y₁ ∪ Y₂) hX0
  obtain ⟨C₃, h₃⟩ := exists_minimalRelation_of_blockCount_le hdat ⟨C₁, hC₁⟩
    ⟨C₂, fun p hp ↦ hC₂ p.swap (mem_solutionSet_swap.2 hp)⟩ ρ hρ P μ
    (fun s hs ↦ hP s (Finset.mem_union_left _ hs)) R τ Λ φ hker hsurj hcomp S hS
    (fun s hs i ↦ hXΛ _ (hμX s (Finset.mem_union_left _ hs) i))
    (fun s hs ↦ hXΛ _ (hNX s (hFG s (Finset.mem_union_right _ hs))))
    (hXΛ _ (hNX _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    (fun j s hs s' hs' I J ↦
      ⟨hYR _ (Finset.mem_union_left _ (hY₁ j s hs s' hs' I J).1),
        hYR _ (Finset.mem_union_left _ (hY₁ j s hs s' hs' I J).2)⟩)
  obtain ⟨C₄, h₄⟩ := exists_minimalRelation_of_blockCount_le hdat.swap ⟨C₂, hC₂⟩
    ⟨C₁, fun p hp ↦ hC₁ p.swap (mem_solutionSet_swap.2 hp)⟩ ρ hρ P μ
    (fun s hs ↦ hP s (Finset.mem_union_right _ hs)) R τ Λ φ hker hsurj hcomp S hS
    (fun s hs i ↦ hXΛ _ (hμX s (Finset.mem_union_right _ hs) i))
    (fun s hs ↦ hXΛ _ (hNX s (hFG s (Finset.mem_union_left _ hs))))
    (hXΛ _ (hNX _ (Finset.mem_insert_self _ _)))
    (fun j s hs s' hs' I J ↦
      ⟨hYR _ (Finset.mem_union_right _ (hY₂ j s hs s' hs' I J).1),
        hYR _ (Finset.mem_union_right _ (hY₂ j s hs s' hs' I J).2)⟩)
  refine ⟨k, inferInstance, inferInstance, S, max C₃ C₄, fun p hp ↦ ?_⟩
  by_cases hle : blockCount (F : Set D) p.1 ≤ blockCount (G : Set D) p.2
  · obtain ⟨m, t, c, z, y, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h₃ p hp hle
    rw [show solutionBlocks (F : Set D) G p = blockCount (F : Set D) p.1 from min_eq_left hle]
    refine ⟨m, t, c, z, y, e, h1, h2, h3, h4, h5, h6, h7, fun i ↦ (h8 i).trans ?_, h9.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by have := Height.logHeight_nonneg z; linarith)
  · obtain ⟨m, t, c, z, y, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      h₄ p.swap (mem_solutionSet_swap.2 hp) (not_le.1 hle).le
    rw [solutionLength_swap] at h9
    rw [show solutionBlocks (F : Set D) G p = blockCount (G : Set D) p.2 from
      min_eq_right (not_le.1 hle).le]
    refine ⟨m, t, c, z, y, e, h1, h2, h3, h4, h5, h6, h7, fun i ↦ (h8 i).trans ?_, h9.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by have := Height.logHeight_nonneg z; linarith)

end BlockCountsUnitEquation
