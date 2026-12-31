/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Main.General
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Quaternion.MulMatrix
public import TauCeti.Algebra.Central.Quaternion

/-!
# The Hamilton quaternions (the problem's motivating example)

For `q ∈ ℍ`, `det_ℝ (L_q) = normSq q ^ 2 = ‖q‖ ^ 4` (Tau Ceti's `Quaternion.det_mulLeft`), and the
norm is multiplicative, so letters of Euclidean norm `> 1` form an expanding set. With
`[ℍ : ℝ] = 4 = 2 ^ 2` and `q_2 = 2`, Theorem 1.2 applies with `c = 1 < 1 / log 2`: "`c = 1` works
for quaternions".
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- **The quaternion criterion**: a set of Hamilton quaternions of Euclidean norm `> 1` is
expanding over `ℝ`. -/
theorem isExpanding_of_one_lt_norm (S : Set (Quaternion ℝ)) (hS : ∀ s ∈ S, 1 < ‖s‖) :
    IsExpanding ℝ S := by
  intro z hz
  have h1 : 1 < ‖z‖ := by
    induction hz using Subsemigroup.closure_induction with
    | mem x hx => exact hS x hx
    | mul x y _ _ hx hy =>
      rw [norm_mul]
      exact one_lt_mul_of_lt_of_le hx hy.le
  rw [Quaternion.det_mulLeft, Quaternion.normSq_eq_norm_mul_self]
  have : 1 < ‖z‖ * ‖z‖ := one_lt_mul_of_lt_of_le h1 h1.le
  have : 1 < (‖z‖ * ‖z‖) ^ 2 := one_lt_pow₀ this two_ne_zero
  exact this.ne'

/-- **Quaternions, `c = 1`**: for finite nonempty alphabets `F, G` of quaternions of norm `> 1` and
nonzero `a, a', b, b'`, only finitely many solutions satisfy `B ≤ L₃ n`. -/
theorem blockBoundHolds_quaternion_one (hSub : schmidt_subspace_effective)
    (hHIT : HilbertIrreducibility) {F G : Finset (Quaternion ℝ)} (hF : F.Nonempty)
    (hG : G.Nonempty) (hF₁ : ∀ s ∈ F, 1 < ‖s‖) (hG₁ : ∀ s ∈ G, 1 < ‖s‖) {a a' b b' : Quaternion ℝ}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    BlockBoundHolds (F : Set (Quaternion ℝ)) G a a' b b' (fun n ↦ scaleL 3 n) 1 := by
  have h0 : ∀ {T : Finset (Quaternion ℝ)}, (∀ s ∈ T, 1 < ‖s‖) → (0 : Quaternion ℝ) ∉ T :=
    fun hT h ↦ absurd (hT 0 h) (by norm_num)
  have hdat : IsBlockDatum ℝ F G a a' b b' :=
    ⟨hF, hG, h0 hF₁, h0 hG₁, ha, ha', hb, hb',
      isExpanding_of_one_lt_norm _ hF₁, isExpanding_of_one_lt_norm _ hG₁⟩
  refine blockBoundHolds_scaleL_three ℝ (Quaternion ℝ) hSub hHIT hdat (d := 2)
    (by rw [Quaternion.finrank_eq_four]; norm_num) le_rfl one_pos ?_
  have hlog : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).2 <| by
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  norm_num
  rw [lt_inv_comm₀ one_pos hpos]
  simpa using hlog

end BlockCountsUnitEquation
