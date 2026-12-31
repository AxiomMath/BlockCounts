/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Main.DegreeOne
public import BlockCountsUnitEquation.Main.LowerBound
public import BlockCountsUnitEquation.Reduction.Relation
public import StacksCore.Algebra.Split.Basic

/-!
# The main theorems for a number-field centre

Theorem 1.2 (`d = 1` finiteness in `Main.DegreeOne`; the lower bound
`B ≥ (L₃ n − L₄ n) / log q_d − O(1)` and finiteness for `B ≤ c L₃ n`, `0 < c < 1 / log q_d`, for
`d ≥ 2`), Theorem 1.1 (the weak block bound for `L₃`) and Corollary 4.1 (the strong block bound for
every `ψ = o(L₃)`, in particular `√(L₄/L₅)` and `1`), for data whose centre `K` is a number field,
conditional on the explicit Subspace Theorem `schmidt_subspace_effective`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Module Filter Asymptotics

section Datum

variable (K D : Type) [Field K] [NumberField K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- **Theorem 1.2, lower bound** (number-field centre): if `[D : K] = d ^ 2` with `d ≥ 2`, every
solution with `n` large satisfies `B ≥ (L₃ n − L₄ n) / log q_d − C`, `q_d = binom(d, ⌊d/2⌋)`. -/
theorem exists_lowerBound_solutionBlocks_of_numberField (hSub : schmidt_subspace_effective)
    {F G : Finset D} {a a' b b' : D} (hdat : IsBlockDatum K F G a a' b b') {d : ℕ}
    (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      N₀ ≤ solutionLength (F : Set D) G p →
        (scaleL 3 (solutionLength (F : Set D) G p) - scaleL 4 (solutionLength (F : Set D) G p)) /
            Real.log (d.choose (d / 2)) - C ≤ solutionBlocks (F : Set D) G p :=
  exists_lowerBound_of_hasMinimalRelation hSub h2
    (hasMinimalRelation K D (hasHeightSpecializations_of_numberField K) hdat hd)

/-- **Theorem 1.2, finiteness** (number-field centre): if `[D : K] = d ^ 2` with `d ≥ 2` and
`0 < c < 1 / log q_d`, only finitely many solutions satisfy `B ≤ c L₃ n`. -/
theorem blockBoundHolds_scaleL_three_of_numberField (hSub : schmidt_subspace_effective)
    {F G : Finset D} {a a' b b' : D} (hdat : IsBlockDatum K F G a a' b b') {d : ℕ}
    (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 1 / Real.log (d.choose (d / 2))) :
    BlockBoundHolds (F : Set D) G a a' b b' (fun n ↦ scaleL 3 n) c :=
  blockBoundHolds_of_hasMinimalRelation hSub h2
    (hasMinimalRelation K D (hasHeightSpecializations_of_numberField K) hdat hd) hc₀ hc

end Datum

/-- **Theorem 1.1** (number-field centre): the weak block bound holds for `φ = L₃`. -/
theorem weakBlockBoundNumberField_scaleL_three (hSub : schmidt_subspace_effective) :
    WeakBlockBoundNumberField fun n ↦ scaleL 3 n := by
  intro K D _ _ _ _ _ _ F G a a' b b' hdat
  obtain ⟨d, hd⟩ : ∃ d, finrank K D = d ^ 2 :=
    ⟨_, (Algebra.IsCentralSimple.degree_sq_eq_finrank K D).symm⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := Module.finrank_pos (R := K) (M := D)
    simp_all
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | h2
  · exact ⟨1, one_pos, (finite_solutionSet_of_finrank_eq_one_of_numberField hSub K D hdat
      (by simpa using hd)).subset fun p hp ↦ hp.1⟩
  · have hq := two_le_choose_half h2
    have hlogq : 0 < Real.log (d.choose (d / 2)) := Real.log_pos (by exact_mod_cast hq)
    refine ⟨1 / (2 * Real.log (d.choose (d / 2))), by positivity,
      blockBoundHolds_scaleL_three_of_numberField K D hSub hdat hd h2 (by positivity) ?_⟩
    gcongr
    linarith

/-- **Corollary 4.1** (number-field centre): the strong block bound holds for every `ψ = o(L₃)`. -/
theorem strongBlockBoundNumberField_of_isLittleO (hSub : schmidt_subspace_effective)
    {ψ : ℕ → ℝ} (hψ : ψ =o[atTop] fun n ↦ scaleL 3 n) : StrongBlockBoundNumberField ψ := by
  intro K D _ _ _ _ _ _ F G a a' b b' hdat C hC
  obtain ⟨c, hc, h⟩ := weakBlockBoundNumberField_scaleL_three hSub K D F G a a' b b' hdat
  exact blockBoundHolds_of_isLittleO hc h (Eventually.of_forall fun n ↦ (scaleL_pos 3 n).le)
    hψ hC

/-- **Corollary 4.1, Report 2's scale** (number-field centre): the strong block bound holds for
`ψ = √(L₄/L₅)`. -/
theorem strongBlockBoundNumberField_sqrt_div (hSub : schmidt_subspace_effective) :
    StrongBlockBoundNumberField fun n ↦ √(scaleL 4 n / scaleL 5 n) :=
  strongBlockBoundNumberField_of_isLittleO hSub sqrt_div_isLittleO_scaleL_three

/-- **Corollary 4.1, Report 1's scale** (number-field centre): the strong block bound holds for
`ψ = 1`. -/
theorem strongBlockBoundNumberField_one (hSub : schmidt_subspace_effective) :
    StrongBlockBoundNumberField fun _ ↦ 1 :=
  strongBlockBoundNumberField_of_isLittleO hSub one_isLittleO_scaleL_three

end BlockCountsUnitEquation
