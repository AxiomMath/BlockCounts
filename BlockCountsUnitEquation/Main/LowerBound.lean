/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Reduction
public import BlockCountsUnitEquation.Heights.MinimalSum
public import BlockCountsUnitEquation.Asymptotics.Scale
public import BlockCountsUnitEquation.Main.Finiteness
public import BlockCountsUnitEquation.Main.LowerBoundAux

/-!
# From the minimal relation to the block bound (Report 3, §4, `d ≥ 2`)

Proposition 2.3 applied to the relation of Proposition 3.2 gives
`n ≪ 1 + m (1 + B) exp (exp (C m log (2m))) ≤ exp (exp (C' M log (2M)))` with
`M = 2 + d q_d ^ B`; three logarithms give `L₃ n ≤ B log q_d + log (1 + B) + O(1)`, hence
`B ≥ (L₃ n − L₄ n) / log q_d − O(1)`, and finiteness for `B ≤ c L₃ n` when `c < 1 / log q_d`. These
are stated for any datum satisfying the conclusion `HasMinimalRelation` of Proposition 3.2, so that
the number-field and the general theorems share them.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Filter NumberField Height

variable {D : Type*} [Ring D]

/-- `B + 1 ≤ 2 + d q ^ B` for `2 ≤ q` and `1 ≤ d`. -/
theorem add_one_le_two_add_mul_pow {B d q : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    B + 1 ≤ 2 + d * q ^ B := by
  have h1 : B < 2 ^ B := Nat.lt_two_pow_self
  have h2 : 2 ^ B ≤ q ^ B := Nat.pow_le_pow_left hq B
  have h3 : q ^ B ≤ d * q ^ B := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The lower bound `B ≥ (L₃ n − L₄ n) / log q_d − C` for solutions with `n ≥ N₀`, from the minimal
relation of Proposition 3.2, for `d ≥ 2`. -/
theorem exists_lowerBound_of_hasMinimalRelation (hSub : schmidt_subspace_effective)
    {F G : Set D} {a a' b b' : D} {d : ℕ} (hd : 2 ≤ d) (hrel : HasMinimalRelation F G a a' b b' d) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ p ∈ solutionSet F G a a' b b', N₀ ≤ solutionLength F G p →
      (scaleL 3 (solutionLength F G p) - scaleL 4 (solutionLength F G p)) /
          Real.log (d.choose (d / 2)) - C ≤ solutionBlocks F G p := by
  obtain ⟨k, _, _, S, C, hrel⟩ := hrel
  obtain ⟨C₂, hC₂, hprop⟩ := logHeight₁_div_le_of_isMinimalVanishingSum hSub S
  obtain ⟨C₃, hC₃⟩ := exists_le_exp_exp_of_le (C := C) hC₂
  have hq := two_le_choose_half hd
  set q := d.choose (d / 2)
  obtain ⟨C', hC'⟩ := exists_scaleL_three_le (d := d) (q := q) (by omega) hq C₃
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  obtain ⟨C'', hC''⟩ := exists_log_one_add_le_scaleL_four (κ := 1 / Real.log q) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC''
  refine ⟨(|C'| + |C''|) / Real.log q, N₀, fun p hp hn => ?_⟩
  set B := solutionBlocks F G p
  set n := solutionLength F G p
  -- three logarithms: `L₃ n ≤ B log q + log (1 + B) + C'`
  have hmain : scaleL 3 n ≤ B * Real.log q + Real.log (1 + B) + C' := by
    obtain ⟨m, t, c, z, y, e, hmin, hz0, hzy, he, hy, hm, ht, hc, hnz⟩ := hrel p hp
    apply hC'
    have hz : ∀ i, IsSUnit S (z i) := by
      intro i
      rw [hzy i]
      refine ⟨Finset.prod_ne_zero_iff.2 fun ν _ ↦ pow_ne_zero _ (hy ν).1, fun v hv ↦ ?_⟩
      rw [map_prod]
      exact Finset.prod_eq_one fun ν _ ↦ by rw [map_pow, (hy ν).2 v hv, one_pow]
    have hU : ∀ i, logHeight₁ (c i) ≤ max 1 (C * (1 + B)) :=
      fun i ↦ (hc i).trans (le_max_right _ _)
    have hH : logHeight z ≤ ((m + 1 : ℕ) : ℝ) * (max 1 (C * (1 + B)) *
        Real.exp (Real.exp (C₂ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))))) := by
      refine (logHeight_le_sum_logHeight₁ z).trans ?_
      calc ∑ i, logHeight₁ (z i)
          ≤ ∑ _i : Fin (m + 1), max 1 (C * (1 + B)) *
              Real.exp (Real.exp (C₂ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa [hz0, div_one] using hprop (m + 1) c z _ (le_max_left _ _) hz hU hmin i 0
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hBM : B + 1 ≤ 2 + d * q ^ B := add_one_le_two_add_mul_pow hq (by omega)
    have h3M : 3 ≤ 2 + d * q ^ B := by
      have : 0 < d * q ^ B := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    refine hC₃ n (logHeight z) (2 + d * (q : ℝ) ^ B) B (m + 1) (logHeight_nonneg z)
      (by exact_mod_cast h3M) (by exact_mod_cast hBM) (by omega) (by exact_mod_cast hm) hnz hH
  have hL4 : 0 ≤ scaleL 4 n := (scaleL_pos 4 n).le
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  rw [← sub_div, div_le_iff₀ hlogq]
  by_cases hBκ : (B : ℝ) ≤ 1 / Real.log q * scaleL 3 n
  · have := hN₀ n hn B hB0 hBκ
    linarith [le_abs_self C', le_abs_self C'']
  · push Not at hBκ
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hlogq] at hBκ
    linarith [abs_nonneg C', abs_nonneg C'']

/-- Finiteness for `B ≤ c L₃ n` when `0 < c < 1 / log q_d`, from the minimal relation, for
`d ≥ 2`. -/
theorem blockBoundHolds_of_hasMinimalRelation (hSub : schmidt_subspace_effective)
    {F G : Finset D} {a a' b b' : D} {d : ℕ} (hd : 2 ≤ d)
    (hrel : HasMinimalRelation (F : Set D) G a a' b b' d) {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 1 / Real.log (d.choose (d / 2))) :
    BlockBoundHolds (F : Set D) G a a' b b' (fun n ↦ scaleL 3 n) c := by
  obtain ⟨C, N₀, hlow⟩ := exists_lowerBound_of_hasMinimalRelation hSub hd hrel
  have hq := two_le_choose_half hd
  set q := d.choose (d / 2)
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have ha : 0 < 1 / Real.log q - c := by linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_mul_scaleL_three_sub_mul_scaleL_four ha (1 / Real.log q)).eventually_gt_atTop C)
  refine (finite_setOf_solutionLength_le F G a a' b b' (max N₀ N₁)).subset ?_
  rintro p ⟨hp, hB⟩
  refine ⟨hp, ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := hlow p hp (by omega)
  have h2 := hN₁ _ (by omega : N₁ ≤ solutionLength (F : Set D) G p)
  have e : (scaleL 3 (solutionLength (F : Set D) G p) - scaleL 4 (solutionLength (F : Set D) G p)) /
      Real.log q = 1 / Real.log q * scaleL 3 (solutionLength (F : Set D) G p) -
        1 / Real.log q * scaleL 4 (solutionLength (F : Set D) G p) := by ring
  rw [e] at h1
  simp only at hB
  linarith

end BlockCountsUnitEquation
