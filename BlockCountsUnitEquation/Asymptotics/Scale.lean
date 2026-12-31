/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Scale
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.IntervalCases

/-!
# Asymptotics of the scales `L_j`

The facts about iterated logarithms that §4 of Report 3 uses: `L_j → ∞`; "taking three
logarithms" of `n ≤ exp (exp (C M log (2M)))` with `M = 2 + d q ^ B`; `log (1 + B) ≤ L₄ n + O(1)`
when `B ≪ L₃ n`; the divergence of `a L₃ − b L₄` for `a > 0`; and that `1` and `√(L₄/L₅)` are
`o(L₃)`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Filter Asymptotics Real

/-- `iteratedLog j x → ∞` as `x → ∞`. -/
theorem tendsto_iteratedLog_atTop (j : ℕ) : Tendsto (iteratedLog j) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih => exact Real.tendsto_log_atTop.comp ih

/-- Eventually every iterate `iteratedLog i n`, `i ≤ j`, is positive. -/
theorem eventually_forall_iteratedLog_pos (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ j, 0 < iteratedLog i (n : ℝ) := by
  have hev : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < iteratedLog i (n : ℝ) := fun i ↦
    ((tendsto_iteratedLog_atTop i).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have key : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (j + 1), 0 < iteratedLog i (n : ℝ) := by
    rw [eventually_all_finset (Finset.range (j + 1))]
    exact fun i _ ↦ hev i
  filter_upwards [key] with n hn i hi
  exact hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- `L_j n = iteratedLog j n` once every iterate `iteratedLog i n`, `i ≤ j`, is positive. -/
theorem scaleL_of_forall_pos {j n : ℕ} (h : ∀ i ≤ j, 0 < iteratedLog i (n : ℝ)) :
    scaleL j n = iteratedLog j n := by
  rw [scaleL, ite_eq_left h]

/-- Eventually `L_j n = iteratedLog j n`. -/
theorem scaleL_eventuallyEq_iteratedLog (j : ℕ) :
    (fun n : ℕ ↦ scaleL j n) =ᶠ[atTop] fun n ↦ iteratedLog j (n : ℝ) :=
  (eventually_forall_iteratedLog_pos j).mono fun _ ↦ scaleL_of_forall_pos

/-- `iteratedLog j n → ∞` along the naturals. -/
theorem iteratedLog_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => iteratedLog j (n : ℝ)) atTop atTop :=
  (tendsto_iteratedLog_atTop j).comp tendsto_natCast_atTop_atTop

/-- Eventually `iteratedLog j n > 1`. -/
theorem iteratedLog_eventually_gt_one (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 < iteratedLog j (n : ℝ) :=
  (iteratedLog_tendsto j).eventually_gt_atTop 1

/-- `L_j n → ∞` as `n → ∞`. -/
theorem tendsto_scaleL_atTop (j : ℕ) : Tendsto (fun n : ℕ ↦ scaleL j n) atTop atTop :=
  ((tendsto_iteratedLog_atTop j).comp tendsto_natCast_atTop_atTop).congr'
    (scaleL_eventuallyEq_iteratedLog j).symm

/-- Eventually `L_{j+1} n = log (L_j n)`. -/
theorem scaleL_succ_eventuallyEq (j : ℕ) :
    (fun n : ℕ ↦ scaleL (j + 1) n) =ᶠ[atTop] fun n ↦ Real.log (scaleL j n) := by
  filter_upwards [scaleL_eventuallyEq_iteratedLog (j + 1), scaleL_eventuallyEq_iteratedLog j]
    with n h1 h2
  rw [h1, h2]
  rfl

/-- `log (2 + d q ^ B) ≤ B log q + log (2 + d)` for `d ≥ 0` and `q ≥ 1`. -/
theorem log_two_add_mul_pow_le {d q : ℝ} (hd : 0 ≤ d) (hq : 1 ≤ q) (B : ℕ) :
    Real.log (2 + d * q ^ B) ≤ B * Real.log q + Real.log (2 + d) := by
  have hq0 : 0 < q ^ B := pow_pos (by linarith) B
  have hqB : 1 ≤ q ^ B := one_le_pow₀ hq
  have h := Real.log_le_log (by nlinarith [mul_nonneg hd hq0.le])
    (show 2 + d * q ^ B ≤ (2 + d) * q ^ B by nlinarith)
  rw [Real.log_mul (show (0 : ℝ) < 2 + d by linarith).ne' hq0.ne', Real.log_pow] at h
  linarith

/-- Taking two logarithms of `x ≤ exp (exp y)` gives `log (log x) ≤ y`. -/
theorem log_log_le_of_le_exp_exp {x y : ℝ} (hx : 0 < x) (hlx : 0 < Real.log x)
    (h : x ≤ exp (exp y)) : Real.log (Real.log x) ≤ y :=
  (Real.log_le_log hlx ((Real.log_le_log hx h).trans_eq (Real.log_exp _))).trans_eq
    (Real.log_exp _)

/-- `exists_scaleL_three_le` with `log M` in place of `log (2M)`. -/
theorem exists_scaleL_three_le_aux {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (C : ℝ) :
    ∃ C' : ℝ, ∀ n B : ℕ,
      (n : ℝ) ≤ exp (exp (C * (2 + d * (q : ℝ) ^ B) * Real.log (2 + d * (q : ℝ) ^ B))) →
        scaleL 3 n ≤ B * Real.log q + Real.log (1 + B) + C' := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set K : ℝ := Real.log C + Real.log (2 + (d : ℝ)) +
    Real.log (Real.log (q : ℝ) + Real.log (2 + (d : ℝ))) with hK
  refine ⟨max 1 K, fun n B hn ↦ ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hl2d : 0 < Real.log (2 + (d : ℝ)) := Real.log_pos (by linarith)
  by_cases hcond : ∀ i ≤ 3, 0 < iteratedLog i (n : ℝ)
  swap
  · rw [scaleL, ite_eq_right hcond]
    linarith [mul_nonneg hB hlq.le, Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + B),
      le_max_left 1 K]
  rw [scaleL_of_forall_pos hcond]
  set m : ℝ := 2 + d * (q : ℝ) ^ B with hm
  have hm0 : 0 < m := by
    have : (0 : ℝ) ≤ d * (q : ℝ) ^ B := by positivity
    linarith
  have hlm : 0 < Real.log m := Real.log_pos (by
    have : (0 : ℝ) ≤ d * (q : ℝ) ^ B := by positivity
    linarith)
  have hlogm : Real.log m ≤ B * Real.log q + Real.log (2 + (d : ℝ)) :=
    log_two_add_mul_pow_le (d := (d : ℝ)) (q := (q : ℝ)) (by positivity) (by linarith) B
  have hn0 : (0 : ℝ) < n := hcond 0 (by norm_num)
  have hn1 : 0 < Real.log (n : ℝ) := hcond 1 (by norm_num)
  have hn2 : 0 < Real.log (Real.log (n : ℝ)) := hcond 2 (by norm_num)
  have h₂ : Real.log (Real.log (n : ℝ)) ≤ C * m * Real.log m :=
    log_log_le_of_le_exp_exp hn0 hn1 hn
  have hC : 0 < C := by
    by_contra! hC
    linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC hm0.le) hlm.le]
  have hexp : Real.log (C * m * Real.log m) = Real.log C + Real.log m + Real.log (Real.log m) := by
    rw [Real.log_mul (mul_pos hC hm0).ne' hlm.ne', Real.log_mul hC.ne' hm0.ne']
  have hs : 0 < Real.log (q : ℝ) + Real.log (2 + (d : ℝ)) := by linarith
  have hll : Real.log (Real.log m)
      ≤ Real.log (1 + B) + Real.log (Real.log (q : ℝ) + Real.log (2 + (d : ℝ))) := by
    rw [← Real.log_mul (by positivity) hs.ne']
    exact Real.log_le_log hlm (hlogm.trans (by nlinarith [mul_nonneg hB hl2d.le]))
  change Real.log (Real.log (Real.log (n : ℝ))) ≤ _
  linarith [Real.log_le_log hn2 h₂, le_max_right 1 K]

/-- **Three logarithms.** For `d ≥ 1`, `q ≥ 2` and any `C`, there is `C'` such that
`n ≤ exp (exp (C M log (2M)))` with `M = 2 + d q ^ B` implies
`L₃ n ≤ B log q + log (1 + B) + C'`. -/
theorem exists_scaleL_three_le {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (C : ℝ) :
    ∃ C' : ℝ, ∀ n B : ℕ,
      (n : ℝ) ≤ exp (exp (C * (2 + d * (q : ℝ) ^ B) * Real.log (2 * (2 + d * (q : ℝ) ^ B)))) →
        scaleL 3 n ≤ B * Real.log q + Real.log (1 + B) + C' := by
  obtain ⟨C', hC'⟩ := exists_scaleL_three_le_aux hd hq (2 * max C 0)
  refine ⟨C', fun n B hn ↦ hC' n B (hn.trans ?_)⟩
  set m : ℝ := 2 + d * (q : ℝ) ^ B
  have hm2 : 2 ≤ m := by
    have : (0 : ℝ) ≤ d * (q : ℝ) ^ B := by positivity
    linarith
  have hlog2m : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have hlog2m_le : Real.log (2 * m) ≤ 2 * Real.log m := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log (by linarith) (by nlinarith)
  refine Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_)
  calc C * m * Real.log (2 * m) ≤ max C 0 * m * Real.log (2 * m) := by
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * m * (2 * Real.log m) := by
        gcongr
    _ = 2 * max C 0 * m * Real.log m := by ring

/-- If `0 ≤ B ≤ κ L₃ n` then `log (1 + B) ≤ L₄ n + C`, for `n` large. -/
theorem exists_log_one_add_le_scaleL_four {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ κ * scaleL 3 n →
      Real.log (1 + B) ≤ scaleL 4 n + C := by
  refine ⟨Real.log (2 * κ), ?_⟩
  filter_upwards [scaleL_eventuallyEq_iteratedLog 3, scaleL_eventuallyEq_iteratedLog 4,
    (iteratedLog_tendsto 3).eventually_gt_atTop (1 / κ)] with n h3 h4 hL B hB0 hB
  have hL0 : 0 < iteratedLog 3 (n : ℝ) := (one_div_pos.2 hκ).trans hL
  have hκL := (div_lt_iff₀ hκ).1 hL
  rw [h3] at hB
  rw [h4, show iteratedLog 4 (n : ℝ) = Real.log (iteratedLog 3 n) from rfl,
    ← Real.log_mul hL0.ne' (mul_pos two_pos hκ).ne']
  exact Real.log_le_log (by linarith) (by nlinarith)

private theorem iteratedLog_succ (j : ℕ) (x : ℝ) :
    iteratedLog (j + 1) x = Real.log (iteratedLog j x) := rfl

-- iteratedLog 3 tends to atTop, built up successively
private theorem iteratedLog3_tendsto :
    Tendsto (fun n : ℕ => iteratedLog 3 n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => iteratedLog 1 n) atTop atTop := by
    refine Real.tendsto_log_atTop.comp h1 |>.congr ?_
    intro n; rfl
  have h3 : Tendsto (fun n : ℕ => iteratedLog 2 n) atTop atTop := by
    refine Real.tendsto_log_atTop.comp h2 |>.congr ?_
    intro n; rfl
  exact Real.tendsto_log_atTop.comp h3 |>.congr (fun n => rfl)

-- eventually all iteratedLog i n positive for i ≤ 4
private theorem iteratedLog_eventually_pos :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ 4, 0 < iteratedLog i n := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => iteratedLog 1 n) atTop atTop := by
    refine Real.tendsto_log_atTop.comp h1 |>.congr ?_
    intro n; rfl
  have h3 : Tendsto (fun n : ℕ => iteratedLog 2 n) atTop atTop := by
    refine Real.tendsto_log_atTop.comp h2 |>.congr ?_
    intro n; rfl
  have h4 : Tendsto (fun n : ℕ => iteratedLog 3 n) atTop atTop := by
    refine Real.tendsto_log_atTop.comp h3 |>.congr ?_
    intro n; rfl
  have h5 : Tendsto (fun n : ℕ => iteratedLog 4 n) atTop atTop := by
    refine Real.tendsto_log_atTop.comp h4 |>.congr ?_
    intro n; rfl
  have p0 := h1.eventually_gt_atTop 0
  have p1 := h2.eventually_gt_atTop 0
  have p2 := h3.eventually_gt_atTop 0
  have p3 := h4.eventually_gt_atTop 0
  have p4 := h5.eventually_gt_atTop 0
  filter_upwards [p0, p1, p2, p3, p4] with n hn0 hn1 hn2 hn3 hn4 i hi
  interval_cases i
  · show (0:ℝ) < (n:ℝ); exact hn0
  · simpa using hn1
  · simpa using hn2
  · simpa using hn3
  · simpa using hn4

-- key single-variable lemma: a*y - b*log y → ∞
private theorem tendsto_mul_sub_mul_log (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun y : ℝ => a * y - b * Real.log y) atTop atTop := by
  have hpoly : Tendsto (fun s : ℝ => a * s^2 - 2 * |b| * s) atTop atTop := by
    have hf2 : Tendsto (fun s : ℝ => a * s - 2 * |b|) atTop atTop :=
      (tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds
    refine (Filter.Tendsto.atTop_mul_atTop₀ (f := fun s : ℝ => s)
      (g := fun s : ℝ => a * s - 2 * |b|) tendsto_id hf2).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    ring
  have hsqrt : Tendsto (fun y : ℝ => a * y - 2 * |b| * Real.sqrt y) atTop atTop := by
    refine (hpoly.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simp only [Function.comp_apply]
    rw [Real.sq_sqrt hy]
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hlogle : Real.log y ≤ 2 * Real.sqrt y := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < y))
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hb : b * Real.log y ≤ |b| * (2 * Real.sqrt y) :=
    mul_le_mul (le_abs_self b) hlogle (Real.log_nonneg hy) (abs_nonneg b)
  linarith

/-- For `a > 0`, `a L₃ n − b L₄ n → ∞`. -/
theorem tendsto_mul_scaleL_three_sub_mul_scaleL_four {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ a * scaleL 3 n - b * scaleL 4 n) atTop atTop := by
  refine ((tendsto_mul_sub_mul_log a b ha).comp (iteratedLog_tendsto 3)).congr' ?_
  filter_upwards [scaleL_eventuallyEq_iteratedLog 3, scaleL_eventuallyEq_iteratedLog 4]
    with n h3 h4
  simp only [Function.comp_apply]
  rw [h3, h4, show iteratedLog 4 (n:ℝ) = Real.log (iteratedLog 3 n) from rfl]

/-- The constant scale `1` (Report 1's) is `o(L₃)`. -/
theorem one_isLittleO_scaleL_three : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun n ↦ scaleL 3 n := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(tendsto_scaleL_atTop 3).eventually_ge_atTop (1 / c)] with n hn
  have h0 : 0 < scaleL 3 n := (one_div_pos.2 hc).trans_le hn
  rw [div_le_iff₀ hc] at hn
  rw [norm_one, Real.norm_of_nonneg h0.le]
  linarith

/-- The scale `√(L₄/L₅)` (Report 2's) is `o(L₃)`. -/
theorem sqrt_div_isLittleO_scaleL_three :
    (fun n : ℕ ↦ √(scaleL 4 n / scaleL 5 n)) =o[atTop] fun n ↦ scaleL 3 n := by
  have hmain : (fun n : ℕ ↦ √(iteratedLog 4 (n:ℝ) / iteratedLog 5 (n:ℝ)))
      =o[atTop] fun n ↦ iteratedLog 3 (n:ℝ) := by
    have hcomp : (fun n : ℕ => (iteratedLog 4 (n:ℝ)) ^ (1/2 : ℝ))
        =o[atTop] fun n => Real.exp (iteratedLog 4 (n:ℝ)) :=
      (isLittleO_rpow_exp_atTop (1/2)).comp_tendsto (iteratedLog_tendsto 4)
    have hexp : ∀ᶠ n : ℕ in atTop, Real.exp (iteratedLog 4 (n:ℝ)) = iteratedLog 3 (n:ℝ) := by
      filter_upwards [iteratedLog_eventually_gt_one 3] with n hn
      change Real.exp (Real.log (iteratedLog 3 (n:ℝ))) = _
      exact Real.exp_log (by linarith)
    have hbigO : (fun n : ℕ ↦ √(iteratedLog 4 (n:ℝ) / iteratedLog 5 (n:ℝ)))
        =O[atTop] fun n => (iteratedLog 4 (n:ℝ)) ^ (1/2 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [iteratedLog_eventually_gt_one 4, iteratedLog_eventually_gt_one 5]
        with n h4 h5
      rw [one_mul, show (1/2 : ℝ) = (1:ℝ)/2 from rfl, Real.rpow_div_two_eq_sqrt 1 (by linarith),
        Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (div_le_self (by linarith) h5.le)
    exact hbigO.trans_isLittleO (hcomp.congr' (EventuallyEq.refl _ _) hexp)
  refine hmain.congr' ?_ (scaleL_eventuallyEq_iteratedLog 3).symm
  filter_upwards [scaleL_eventuallyEq_iteratedLog 4, scaleL_eventuallyEq_iteratedLog 5]
    with n h4 h5
  rw [h4, h5]

end BlockCountsUnitEquation
