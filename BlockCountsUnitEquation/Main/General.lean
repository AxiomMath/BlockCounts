/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Main.NumberField
public import BlockCountsUnitEquation.Specialization.Basic
public import BlockCountsUnitEquation.Main.GeneralDegreeOne
public import StacksCore.Algebra.Split.Basic

/-!
# The main theorems for a general centre of characteristic zero

Theorem 1.2, Theorem 1.1 and Corollary 4.1 for every datum (`D` a division algebra of
characteristic zero, finite-dimensional over its centre `K`), conditional on the explicit Subspace
Theorem and on Hilbert's irreducibility theorem over `ℚ` (through Lemma 3.1).
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Module Filter Asymptotics Height

/-- `x ↦ C x log (2 x)` is monotone on `[1, ∞)` for `0 ≤ C`. -/
theorem mul_mul_log_two_mul_le_of_le {C x y : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) (hxy : x ≤ y) :
    C * x * Real.log (2 * x) ≤ C * y * Real.log (2 * y) :=
  calc C * x * Real.log (2 * x) ≤ C * y * Real.log (2 * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hC)
          (Real.log_nonneg (by linarith))
    _ ≤ C * y * Real.log (2 * y) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
          (mul_nonneg hC (by linarith))

section Datum

variable (K D : Type) [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- **Theorem 1.2, `d = 1`**: the unit equation has only finitely many solutions. -/
theorem finite_solutionSet_of_finrank_eq_one (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') (h1 : finrank K D = 1) :
    (solutionSet (F : Set D) G a a' b b').Finite := by
  classical
  have hK := hasHeightSpecializations hHIT K
  obtain ⟨k, _, _, S, C, hC⟩ := hasMinimalRelation K D hK hdat (d := 1) (by simpa using h1)
  obtain ⟨C₂, hC₂, hP⟩ := logHeight₁_div_le_of_isMinimalVanishingSum hSub S
  have hcomm := mul_comm_of_finrank_eq_one h1
  set U : ℝ := 1 + |C| * (1 + F.card) with hU_def
  have hU : 1 ≤ U := by linarith [show 0 ≤ |C| * (1 + F.card) by positivity]
  set W : ℝ := U * Real.exp (Real.exp (C₂ * 3 * Real.log (2 * 3))) with hW_def
  have hW : 0 ≤ W := by positivity
  refine (finite_setOf_solutionLength_le F G a a' b b' ⌈|C| * (1 + 3 * W)⌉₊).subset
    fun p hp ↦ ⟨hp, ?_⟩
  obtain ⟨m, t, c, z, y, e, hmin, hz0, hzy, -, hy, hm, -, hc, hn⟩ := hC p hp
  have hB : solutionBlocks (F : Set D) G p ≤ F.card :=
    (min_le_left _ _).trans (blockCount_le_card_of_mul_comm hcomm F hp.1)
  have hm3 : m + 1 ≤ 3 := by simpa using hm
  have hcU : ∀ i, logHeight₁ (c i) ≤ U := by
    intro i
    have hBr : (solutionBlocks (F : Set D) G p : ℝ) ≤ F.card := by exact_mod_cast hB
    calc logHeight₁ (c i) ≤ C * (1 + solutionBlocks (F : Set D) G p) := hc i
      _ ≤ |C| * (1 + solutionBlocks (F : Set D) G p) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (1 + F.card) := by gcongr
      _ ≤ U := by linarith
  have hzS : ∀ i, IsSUnit S (z i) := fun i ↦ (hzy i) ▸ isSUnit_prod_pow hy (e i)
  have hzW : ∀ i, logHeight₁ (z i) ≤ W := by
    intro i
    have := hP (m + 1) c z U hU hzS hcU hmin i 0
    rw [hz0, div_one] at this
    refine this.trans ?_
    have hm3' : ((m + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hm3
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
      (mul_mul_log_two_mul_le_of_le hC₂.le hm1 hm3'))) (by linarith)
  have hz : logHeight z ≤ 3 * W := by
    calc logHeight z ≤ ∑ i, logHeight₁ (z i) := logHeight_le_sum_logHeight₁_of_degreeOne z
      _ ≤ ∑ _i : Fin (m + 1), W := Finset.sum_le_sum fun i _ ↦ hzW i
      _ = (m + 1 : ℕ) * W := by simp
      _ ≤ 3 * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hm3) hW
  have hn' : (solutionLength (F : Set D) G p : ℝ) ≤ |C| * (1 + 3 * W) :=
    calc (solutionLength (F : Set D) G p : ℝ) ≤ C * (1 + logHeight z) := hn
      _ ≤ |C| * (1 + logHeight z) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [logHeight_nonneg z])
      _ ≤ |C| * (1 + 3 * W) := by gcongr
  exact_mod_cast hn'.trans (Nat.le_ceil _)

/-- **Theorem 1.2, lower bound**: if `[D : K] = d ^ 2` with `d ≥ 2`, every solution with `n` large
satisfies `B ≥ (L₃ n − L₄ n) / log q_d − C`. -/
theorem exists_lowerBound_solutionBlocks (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      N₀ ≤ solutionLength (F : Set D) G p →
        (scaleL 3 (solutionLength (F : Set D) G p) - scaleL 4 (solutionLength (F : Set D) G p)) /
            Real.log (d.choose (d / 2)) - C ≤ solutionBlocks (F : Set D) G p :=
  exists_lowerBound_of_hasMinimalRelation hSub h2
    (hasMinimalRelation K D (hasHeightSpecializations hHIT K) hdat hd)

/-- **Theorem 1.2, finiteness**: if `[D : K] = d ^ 2` with `d ≥ 2` and `0 < c < 1 / log q_d`, only
finitely many solutions satisfy `B ≤ c L₃ n`. -/
theorem blockBoundHolds_scaleL_three (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) {c : ℝ}
    (hc₀ : 0 < c) (hc : c < 1 / Real.log (d.choose (d / 2))) :
    BlockBoundHolds (F : Set D) G a a' b b' (fun n ↦ scaleL 3 n) c :=
  blockBoundHolds_of_hasMinimalRelation hSub h2
    (hasMinimalRelation K D (hasHeightSpecializations hHIT K) hdat hd) hc₀ hc

end Datum

/-- **Theorem 1.1**: the weak block bound holds for `φ = L₃`. -/
theorem weakBlockBound_scaleL_three (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) : WeakBlockBound fun n ↦ scaleL 3 n := by
  intro K D _ _ _ _ _ _ F G a a' b b' hdat
  set d := Algebra.IsCentralSimple.degree K D
  have hd : finrank K D = d ^ 2 := (Algebra.IsCentralSimple.degree_sq_eq_finrank K D).symm
  have hd0 : 0 < d := Algebra.IsCentralSimple.degree_pos K D
  rcases Nat.lt_or_ge d 2 with hlt | h2
  · have h1 : finrank K D = 1 := by
      rw [hd, show d = 1 by omega, one_pow]
    exact ⟨1, one_pos, (finite_solutionSet_of_finrank_eq_one K D hSub hHIT hdat h1).subset
      fun p hp ↦ hp.1⟩
  · have hq : (2 : ℝ) ≤ (d.choose (d / 2) : ℕ) := by
      have := Nat.choose_le_middle 1 d
      rw [Nat.choose_one_right] at this
      exact_mod_cast h2.trans this
    have hlog : 0 < Real.log (d.choose (d / 2)) := Real.log_pos (by linarith)
    refine ⟨1 / (2 * Real.log (d.choose (d / 2))), by positivity,
      blockBoundHolds_scaleL_three K D hSub hHIT hdat hd h2 (by positivity) ?_⟩
    exact one_div_lt_one_div_of_lt hlog (by linarith)

/-- **Corollary 4.1**: the strong block bound holds for every `ψ = o(L₃)`. -/
theorem strongBlockBound_of_isLittleO (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) {ψ : ℕ → ℝ} (hψ : ψ =o[atTop] fun n ↦ scaleL 3 n) :
    StrongBlockBound ψ := by
  intro K D _ _ _ _ _ _ F G a a' b b' hdat C hC
  obtain ⟨c, hc, hbound⟩ := weakBlockBound_scaleL_three hSub hHIT K D F G a a' b b' hdat
  exact blockBoundHolds_of_isLittleO hc hbound
    ((tendsto_scaleL_atTop 3).eventually_ge_atTop 0) hψ hC

/-- **Corollary 4.1, Report 2's scale**: the strong block bound holds for `ψ = √(L₄/L₅)`. -/
theorem strongBlockBound_sqrt_div (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) : StrongBlockBound fun n ↦ √(scaleL 4 n / scaleL 5 n) :=
  strongBlockBound_of_isLittleO hSub hHIT sqrt_div_isLittleO_scaleL_three

/-- **Corollary 4.1, Report 1's scale**: the strong block bound holds for `ψ = 1`. -/
theorem strongBlockBound_one (hSub : schmidt_subspace_effective) (hHIT : HilbertIrreducibility) :
    StrongBlockBound fun _ ↦ 1 :=
  strongBlockBound_of_isLittleO hSub hHIT one_isLittleO_scaleL_three

end BlockCountsUnitEquation
