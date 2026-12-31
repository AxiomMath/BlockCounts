/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Scale
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Auxiliary facts for the lower bound

The height of a tuple is at most the sum of the heights of its coordinates; the real inequality
turning `n ≪ 1 + h([z])` and Proposition 2.3's bound into `n ≤ exp (exp (C M log (2M)))`; the
positivity of the scales; and `q_d ≥ 2` for `d ≥ 2`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Height Real

/-- The scales are positive. -/
theorem scaleL_pos (j n : ℕ) : 0 < scaleL j n := by
  unfold scaleL
  split_ifs with h
  · exact h j le_rfl
  · exact one_pos

/-- `q_d = binom(d, ⌊d/2⌋) ≥ 2` for `d ≥ 2`. -/
theorem two_le_choose_half {d : ℕ} (hd : 2 ≤ d) : 2 ≤ d.choose (d / 2) := by
  have := Nat.choose_le_middle 1 d
  rw [Nat.choose_one_right] at this
  omega

section HeightSum

open Function Finset Multiset

-- suggested change: drop the unused hypothesis `hf`; the bound holds for any `f`.
/-- Per-place bound: the sup of nonnegative values is at most the product of `max (·) 1`. -/
lemma iSup_le_prod_max_one {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ⨆ i, f i ≤ ∏ i, max (f i) 1 := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · rw [iSup_of_empty', Real.sSup_empty]
    exact Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_right _ _)
  · refine ciSup_le fun j ↦ ?_
    calc f j ≤ max (f j) 1 := le_max_left _ _
      _ = max (f j) 1 * 1 := (mul_one _).symm
      _ ≤ max (f j) 1 * ∏ i ∈ Finset.univ.erase j, max (f i) 1 :=
          mul_le_mul_of_nonneg_left (Finset.one_le_prod₀ fun i _ ↦ le_max_right (f i) 1)
            (zero_le_one.trans (le_max_right _ _))
      _ = ∏ i, max (f i) 1 :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ max (f i) 1) (Finset.mem_univ j)

-- suggested change: drop the unused hypothesis `hg1`.
/-- Monotonicity of `finprod` for nonnegative functions bounded above by a function `≥ 1`,
with finite support. -/
lemma finprod_le_finprod_of_le {α : Type*} {f g : α → ℝ}
    (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite)
    (hf0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (hg1 : ∀ x, 1 ≤ g x) :
    ∏ᶠ x, f x ≤ ∏ᶠ x, g x := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp),
    finprod_eq_prod_of_mulSupport_subset g (s := hf.toFinset ∪ hg.toFinset) (by simp),
    Finset.prod_subset Finset.subset_union_left fun x _ hx ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] at hx]
  exact Finset.prod_le_prod₀ (fun x _ ↦ hf0 x) (fun x _ ↦ hfg x)

open Height.AdmissibleAbsValues in
/-- Only finitely many nonarchimedean places `v` have `max (v x) 1 ≠ 1`. -/
lemma finite_mulSupport_max_nonarchAbsVal {K : Type*} [Field K] [AdmissibleAbsValues K]
    (x : K) :
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal ↦ max (v.val x) 1).Finite := by
  rcases eq_or_ne x 0 with h | h
  · simp only [h]
    convert (Set.finite_empty : (∅ : Set _).Finite)
    simp [Function.mulSupport]
  · refine Set.Finite.subset (Height.AdmissibleAbsValues.hasFiniteMulSupport h) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hcon
    apply hv
    rw [hcon, max_self]

open Height.AdmissibleAbsValues in
/-- For a nonzero tuple `z`, only finitely many nonarchimedean places `v` have
`⨆ i, v (z i) ≠ 1`. -/
lemma finite_mulSupport_iSup_nonarchAbsVal {K : Type*} [Field K] [AdmissibleAbsValues K]
    {m : ℕ} {z : Fin m → K} (hz : z ≠ 0) :
    (Function.mulSupport
      fun v : AdmissibleAbsValues.nonarchAbsVal ↦ ⨆ i, v.val (z i)).Finite := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
  have hsub : Function.mulSupport
      (fun v : AdmissibleAbsValues.nonarchAbsVal ↦ ⨆ i, v.val (z i))
      ⊆ ⋃ i ∈ {i : Fin m | z i ≠ 0},
        Function.mulSupport (fun v : AdmissibleAbsValues.nonarchAbsVal ↦ v.val (z i)) := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport]
    by_contra hcon
    push Not at hcon
    apply hv
    have : Nonempty (Fin m) := ⟨i₀⟩
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · rcases eq_or_ne (z i) 0 with h | h
      · rw [h, v.val.map_zero]
        exact zero_le_one
      · rw [hcon i h]
    · rw [← hcon i₀ hi₀]
      exact Finite.le_ciSup_of_le i₀ le_rfl
  exact (Set.Finite.biUnion (Set.toFinite {i : Fin m | z i ≠ 0})
    fun i hi ↦ Height.AdmissibleAbsValues.hasFiniteMulSupport hi).subset hsub

open Height.AdmissibleAbsValues in
/-- The multiplicative height of a tuple is at most the product of the multiplicative
heights of its coordinates. -/
theorem mulHeight_le_prod_mulHeight₁ {K : Type*} [Field K] [AdmissibleAbsValues K] {m : ℕ}
    (z : Fin m → K) : mulHeight z ≤ ∏ i, mulHeight₁ (z i) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [mulHeight_zero]
    exact Finset.one_le_prod₀ fun i _ ↦ one_le_mulHeight₁ _
  rw [mulHeight_eq hz]
  simp only [mulHeight₁_eq, Finset.prod_mul_distrib]
  classical
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (Finset.prod_nonneg fun i _ ↦ Multiset.prod_map_nonneg
      fun v _ ↦ zero_le_one.trans (le_max_right _ _))
  · change (archAbsVal.map fun v ↦ ⨆ i, v (z i)).prod
        ≤ ∏ i, (archAbsVal.map fun v ↦ max (v (z i)) 1).prod
    rw [show (∏ i, (archAbsVal.map fun v ↦ max (v (z i)) 1).prod)
          = Multiset.prod (Finset.univ.val.map
              (fun i ↦ Multiset.prod (archAbsVal.map fun v ↦ max (v (z i)) 1))) from rfl,
      Multiset.prod_map_prod_map]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      (fun v _ ↦ iSup_le_prod_max_one _ fun i ↦ v.nonneg _)
  · rw [prod_finprod_comm _ _ fun i _ ↦ finite_mulSupport_max_nonarchAbsVal (z i)]
    refine finprod_le_finprod_of_le (finite_mulSupport_iSup_nonarchAbsVal hz) ?_
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (fun v ↦ iSup_le_prod_max_one _ fun i ↦ v.val.nonneg _)
      (fun v ↦ Finset.one_le_prod₀ (fun a _ ↦ le_max_right _ _))
    refine Set.Finite.subset
      (Set.finite_iUnion fun i : Fin m ↦ finite_mulSupport_max_nonarchAbsVal (z i)) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    rw [Set.mem_iUnion]
    by_contra hcon
    push Not at hcon
    exact hv (Finset.prod_eq_one fun a _ ↦ by simpa [Function.mem_mulSupport] using hcon a)

/-- The logarithmic height of a tuple is at most the sum of the logarithmic heights
of its coordinates. -/
theorem logHeight_le_sum_logHeight₁ {K : Type*} [Field K] [AdmissibleAbsValues K] {m : ℕ}
    (z : Fin m → K) : logHeight z ≤ ∑ i, logHeight₁ (z i) := by
  calc logHeight z = log (mulHeight z) := logHeight_eq_log_mulHeight z
    _ ≤ log (∏ i, mulHeight₁ (z i)) :=
        Real.log_le_log (mulHeight_pos z) (mulHeight_le_prod_mulHeight₁ z)
    _ = ∑ i, log (mulHeight₁ (z i)) :=
        Real.log_prod (fun i _ ↦ mulHeight₁_ne_zero _)
    _ = ∑ i, logHeight₁ (z i) := by simp [logHeight₁_eq_log_mulHeight₁]

end HeightSum

/-- `log (2 X K²) ≤ (2 + 2 C) M` when `1 ≤ X ≤ M` and `1 ≤ K ≤ 1 + C M`. -/
lemma log_two_mul_mul_sq_le {C M X K : ℝ} (hX : 1 ≤ X) (hXM : X ≤ M) (hK : 1 ≤ K)
    (hKM : K ≤ 1 + C * M) : Real.log (2 * X * K ^ 2) ≤ (2 + 2 * C) * M := by
  have hX0 : 0 < X := by linarith
  have hK0 : 0 < K := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 * X by linarith)
  have h₂ := Real.log_le_log hK0 hKM
  have h₃ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + C * M by linarith)
  push_cast
  nlinarith

/-- `x ↦ c x log (2x)` is monotone on `[1, ∞)` for `0 ≤ c`, and so is its exponential. -/
lemma exp_mul_mul_log_two_mul_le {c X M : ℝ} (hc : 0 ≤ c) (hX : 1 ≤ X) (hXM : X ≤ M) :
    exp (c * X * Real.log (2 * X)) ≤ exp (c * M * Real.log (2 * M)) := by
  have hL : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hLL : Real.log (2 * X) ≤ Real.log (2 * M) := Real.log_le_log (by linarith) (by linarith)
  exact Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXM hc) hL).trans
      (mul_le_mul_of_nonneg_left hLL (mul_nonneg hc (by linarith))))

/-- For `3 ≤ M`, `(2 + 2C) M + exp (C₂ M log (2M)) ≤ exp (C₃ M log (2M))` with
`C₃ = C₂ + 1 + √((20 + 8C)/3) / log 2`. -/
lemma mul_add_exp_le_exp_of_three_le {C C₂ M : ℝ} (hC : 0 < C) (hC₂ : 0 < C₂) (hM : 3 ≤ M) :
    (2 + 2 * C) * M + exp (C₂ * M * Real.log (2 * M)) ≤
      exp ((C₂ + 1 + Real.sqrt ((20 + 8 * C) / 3) / Real.log 2) * M * Real.log (2 * M)) := by
  set S : ℝ := Real.sqrt ((20 + 8 * C) / 3) with hS
  set C₃ : ℝ := C₂ + 1 + S / Real.log 2 with hC₃def
  have hMpos : (0:ℝ) < M := by linarith
  have hL2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL2LM : Real.log 2 ≤ Real.log (2 * M) := Real.log_le_log (by norm_num) (by linarith)
  have hSsq : S ^ 2 = (20 + 8 * C) / 3 := by
    rw [hS]
    exact Real.sq_sqrt (by positivity)
  have hSnn : 0 ≤ S := Real.sqrt_nonneg _
  have hd : 0 ≤ S / Real.log 2 := by positivity
  have hC₃pos : 0 < C₃ := by
    simp only [hC₃def]
    linarith
  set a : ℝ := C₃ * Real.log 2 with ha
  have haS : a ≥ S := by
    simp only [ha, hC₃def]
    have h0 : 0 ≤ (C₂ + 1) * Real.log 2 := by positivity
    have hdiv : S / Real.log 2 * Real.log 2 = S := by field_simp
    nlinarith [h0, hdiv]
  have hpart1 : exp (C₂ * M * Real.log (2 * M)) ≤ (1 / 2) * exp (C₃ * M * Real.log (2 * M)) := by
    have hhalf : (1 / 2 : ℝ) * exp (C₃ * M * Real.log (2 * M))
        = exp (C₃ * M * Real.log (2 * M) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
      ring
    rw [hhalf]
    apply Real.exp_le_exp.mpr
    have hdiff : (C₃ - C₂) * (M * Real.log (2 * M)) ≥ Real.log 2 := by
      have h1 : C₃ - C₂ ≥ 1 := by
        simp only [hC₃def]
        linarith
      have h2 : M * Real.log (2 * M) ≥ 3 * Real.log 2 := mul_le_mul hM hL2LM hL2.le hMpos.le
      nlinarith [hL2]
    nlinarith [hdiff]
  have hpart2 : (2 + 2 * C) * M ≤ (1 / 2) * exp (C₃ * M * Real.log (2 * M)) := by
    have haM : a * M ≤ C₃ * M * Real.log (2 * M) := by
      simp only [ha]
      have : C₃ * Real.log 2 * M ≤ C₃ * Real.log (2 * M) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2LM hC₃pos.le) hMpos.le
      linarith [this]
    have haMnn : 0 ≤ a * M := mul_nonneg (le_of_lt (by positivity)) hMpos.le
    have hexp_lower : (a * M) ^ 2 / 2 ≤ exp (a * M) := by
      have := Real.quadratic_le_exp_of_nonneg haMnn
      linarith
    have hmono : exp (a * M) ≤ exp (C₃ * M * Real.log (2 * M)) := Real.exp_le_exp.mpr haM
    have ha2 : a ^ 2 ≥ (8 + 8 * C) / 3 := by
      have : a ^ 2 ≥ S ^ 2 := by nlinarith [haS, hSnn]
      rw [hSsq] at this
      linarith
    have key : (2 + 2 * C) * M ≤ (1 / 2) * ((a * M) ^ 2 / 2) := by
      have hMm : (0:ℝ) < 2 + 2 * C := by linarith
      nlinarith [ha2, hM, mul_pos hMpos hMpos, mul_pos hMm hMpos,
        mul_le_mul_of_nonneg_right ha2 (mul_pos hMpos hMpos).le]
    linarith [key, hexp_lower, hmono]
  linarith [hpart1, hpart2]

/-- The real inequality behind "taking three logarithms": `n ≤ C (1 + H)` and
`0 ≤ H ≤ X U exp (exp (C₂ X log (2X)))`, with `X ≤ M`, `U = max 1 (C (1 + B))` and `B + 1 ≤ M`,
give `n ≤ exp (exp (C₃ M log (2M)))`. -/
theorem exists_le_exp_exp_of_le {C C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ C₃ : ℝ, ∀ (n H M : ℝ) (B X : ℕ), 0 ≤ H → 3 ≤ M → (B : ℝ) + 1 ≤ M → 1 ≤ X → (X : ℝ) ≤ M →
      n ≤ C * (1 + H) →
      H ≤ X * (max 1 (C * (1 + B)) * exp (exp (C₂ * X * Real.log (2 * X)))) →
      n ≤ exp (exp (C₃ * M * Real.log (2 * M))) := by
  refine ⟨C₂ + 1 + Real.sqrt ((20 + 8 * max C 0) / 3) / Real.log 2, ?_⟩
  intro n H M B X hH hM hB hX1 hXM hn hHexp
  rcases le_or_gt C 0 with hC | hC
  · exact hn.trans ((mul_nonpos_of_nonpos_of_nonneg hC (by linarith)).trans (Real.exp_pos _).le)
  rw [max_eq_left hC.le]
  have hBnn : (0:ℝ) ≤ (B:ℝ) := Nat.cast_nonneg B
  have hX : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
  have hXpos : (0:ℝ) < (X:ℝ) := by linarith
  set K : ℝ := max 1 (C * (1 + B)) with hK
  have hK1 : (1:ℝ) ≤ K := le_max_left _ _
  have hKC : C ≤ K := le_trans (by nlinarith) (le_max_right _ _)
  have hKM : K ≤ 1 + C * M :=
    max_le (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left hB hC.le])
  have hKpos : (0:ℝ) < K := by linarith
  set E : ℝ := exp (exp (C₂ * X * Real.log (2 * X))) with hE
  have hEpos : (0:ℝ) < E := Real.exp_pos _
  have hE1 : (1:ℝ) ≤ E := Real.one_le_exp (Real.exp_pos _).le
  have hXK1 : (1:ℝ) ≤ (X:ℝ) * K := by nlinarith
  have hXKE1 : (1:ℝ) ≤ (X:ℝ) * K * E := by nlinarith
  have hstepA : C * (1 + H) ≤ 2 * (X:ℝ) * K ^ 2 * E := by
    have h1H : 1 + H ≤ 2 * ((X:ℝ) * K * E) := by nlinarith
    have h2 : C * (1 + H) ≤ C * (2 * ((X:ℝ) * K * E)) := mul_le_mul_of_nonneg_left h1H hC.le
    have h3 : C * (2 * ((X:ℝ) * K * E)) ≤ 2 * (X:ℝ) * K ^ 2 * E := by
      nlinarith [mul_nonneg (mul_nonneg hXpos.le hKpos.le) hEpos.le]
    linarith
  have hstepB : 2 * (X:ℝ) * K ^ 2 * E
      = exp (Real.log (2 * (X:ℝ) * K ^ 2) + exp (C₂ * X * Real.log (2 * X))) := by
    rw [Real.exp_add, Real.exp_log (by positivity), hE]
  rw [hstepB] at hstepA
  refine hn.trans (hstepA.trans (Real.exp_le_exp.mpr ?_))
  linarith [log_two_mul_mul_sq_le hX hXM hK1 hKM, exp_mul_mul_log_two_mul_le hC₂.le hX hXM,
    mul_add_exp_le_exp_of_three_le hC hC₂ hM]

end BlockCountsUnitEquation
