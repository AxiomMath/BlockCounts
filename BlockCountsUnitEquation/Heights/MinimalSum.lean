/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Heights.UnitEquation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Heights in a minimal vanishing sum (Report 3, Proposition 2.3)

A vanishing sum `∑ bᵢ zᵢ = 0` of `S₀`-units with coefficients of height `≤ V` is split, by
Lemma 2.2, into vanishing rows with smaller supports until on every terminal support all ratios
`zᵢ / zⱼ` have bounded height. For a minimal sum the terminal supports form a connected graph,
and heights add along paths. Heights are Mathlib's `Height.logHeight₁` (relative to `k`); the
factor `[k : ℚ]` relating them to the report's absolute heights is absorbed into `C`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height Module

variable {k : Type} [Field k] [NumberField k]

namespace MinimalSum

/-- A `0`/`1`-valued tuple has multiplicative height at most `1`. -/
theorem mulHeight_le_one_of_zero_one {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → k)
    (hB : ∀ j, B j = 0 ∨ B j = 1) :
    mulHeight B ≤ 1 := by
  have hfin : ∀ (y : ι → k), y ≠ 0 →
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := k) ↦
        ⨆ i, v.val (y i)).HasFiniteMulSupport := by
    intro y hy
    apply Set.Finite.subset (s := ⋃ i ∈ {i | y i ≠ 0}, Function.mulSupport
        (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := k) ↦ v.val (y i)))
    · exact (Set.toFinite _).biUnion fun i hi ↦
        Height.AdmissibleAbsValues.hasFiniteMulSupport (K := k) hi
    · rw [Function.mulSupport_subset_iff']
      intro v hv
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hv
      have hval : ∀ i, y i ≠ 0 → v.val (y i) = 1 := by
        intro i hi
        by_contra hcon
        exact hv i hi hcon
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
      have hle : ∀ i, v.val (y i) ≤ 1 := by
        intro i
        rcases eq_or_ne (y i) 0 with h | h
        · simp [h]
        · rw [hval i h]
      refine le_antisymm (ciSup_le fun i ↦ hle i) ?_
      calc (1 : ℝ) = v.val (y i₀) := (hval i₀ hi₀).symm
        _ ≤ ⨆ i, v.val (y i) := Finite.le_ciSup_of_le i₀ le_rfl
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  rw [Height.mulHeight_eq hB0]
  have key : ∀ (v : AbsoluteValue k ℝ) (i : ι), v (B i) ≤ 1 := by
    intro v i
    rcases hB i with h | h <;> simp [h]
  have harch_le : (Height.AdmissibleAbsValues.archAbsVal (K := k).map
      fun v ↦ ⨆ i, v (B i)).prod ≤ 1 := by
    calc (Height.AdmissibleAbsValues.archAbsVal (K := k).map
        fun v ↦ ⨆ i, v (B i)).prod
        ≤ (Height.AdmissibleAbsValues.archAbsVal (K := k).map (fun _ ↦ (1 : ℝ))).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
            (fun v _ ↦ ciSup_le fun i ↦ key v i)
      _ = 1 := by simp
  have hnonarch_le : (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := k),
      ⨆ i, v.val (B i)) ≤ 1 := by
    calc (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := k), ⨆ i, v.val (B i))
        ≤ ∏ᶠ _v : Height.AdmissibleAbsValues.nonarchAbsVal (K := k), (1 : ℝ) :=
          finprod_le_finprod₀ (hfin B hB0)
            (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (by fun_prop) (fun v ↦ ciSup_le fun i ↦ key v.val i)
      _ = 1 := finprod_one
  exact (mul_le_of_le_one_left (finprod_nonneg fun v : Height.AdmissibleAbsValues.nonarchAbsVal
    (K := k) ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) harch_le).trans hnonarch_le

end MinimalSum

open MinimalSum in
/-- If `x₁ + ⋯ + x_r = 1`, then `h(xᵢ) ≤ h([x]) + [k : ℚ] log r` (relative heights): the maximum of
the `|xⱼ|_v` is at least `1` at a finite place and at least `1 / r` at an infinite place. -/
theorem logHeight₁_le_logHeight_add_of_sum_eq_one {r : ℕ} {x : Fin r → k}
    (hsum : ∑ i, x i = 1) (i : Fin r) :
    logHeight₁ (x i) ≤ logHeight x + finrank ℚ k * Real.log r := by
  have hr : 0 < r := i.pos
  have : Nonempty (Fin r) := ⟨i⟩
  have : Nonempty (Fin 2 × Fin r) := ⟨(0, i)⟩
  set B : Fin 2 × Fin r → k := fun p ↦ if p.1 = 0 then (if p.2 = i then 1 else 0) else 1 with hBdef
  have hB01 : ∀ j, B j = 0 ∨ B j = 1 := by
    rintro ⟨a, b⟩
    by_cases ha : a = 0
    · by_cases hb : b = i <;> simp [hBdef, ha, hb]
    · simp [hBdef, ha]
  have hlin : (![x i, 1] : Fin 2 → k) = fun j ↦ ∑ l, B (j, l) * x l := by
    ext j
    fin_cases j
    · simp only [hBdef]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · change (1 : k) = ∑ l, B (1, l) * x l
      rw [← hsum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [hBdef]
  have hbound : mulHeight (![x i, 1] : Fin 2 → k)
      ≤ (r : ℝ) ^ totalWeight k * mulHeight B * mulHeight x := by
    have := mulHeight_linearMap_apply_le (ι' := Fin 2) (ι := Fin r) B x
    rw [Nat.card_fin] at this
    rw [hlin]
    convert this using 3
  rw [logHeight₁_eq_logHeight, logHeight_eq_log_mulHeight]
  have hBpos : 0 < mulHeight B := mulHeight_pos B
  have hxpos : 0 < mulHeight x := mulHeight_pos x
  have hrw : (0 : ℝ) < (r : ℝ) ^ totalWeight k := by positivity
  have hBle : mulHeight B ≤ 1 := mulHeight_le_one_of_zero_one B hB01
  calc Real.log (mulHeight (![x i, 1] : Fin 2 → k))
      ≤ Real.log ((r : ℝ) ^ totalWeight k * mulHeight B * mulHeight x) :=
        Real.log_le_log (mulHeight_pos _) hbound
    _ = Real.log ((r : ℝ) ^ totalWeight k) + Real.log (mulHeight B)
          + Real.log (mulHeight x) := by
        rw [Real.log_mul (by positivity) (ne_of_gt hxpos),
          Real.log_mul (ne_of_gt hrw) (ne_of_gt hBpos)]
    _ ≤ Real.log ((r : ℝ) ^ totalWeight k) + 0 + Real.log (mulHeight x) := by
        gcongr
        exact Real.log_nonpos (le_of_lt hBpos) hBle
    _ = logHeight x + finrank ℚ k * Real.log r := by
        rw [Real.log_pow, add_zero, ← logHeight_eq_log_mulHeight,
          NumberField.totalWeight_eq_finrank]
        ring

namespace MinimalSum

/-- A finite place takes nonzero values in the integer powers of the norm of its prime. -/
theorem exists_finitePlace_apply_eq_absNorm_zpow (v : FinitePlace k) (b : k) (hb : b ≠ 0) :
    ∃ e : ℤ, v b = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ e := by
  have hvb : v b = ‖FinitePlace.embedding v.maximalIdeal b‖ := by
    conv_lhs => rw [← FinitePlace.mk_maximalIdeal v]
    exact FinitePlace.mk_apply _ _
  rw [hvb, FinitePlace.norm_embedding']
  have hx : v.maximalIdeal.valuation k b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have he : ((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal)) ≠ 0 := by
    have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 :=
      (Ideal.absNorm_ne_zero_iff _).2 inferInstance
    simpa using h1
  refine ⟨(v.maximalIdeal.valuation k b).log, ?_⟩
  rw [WithZeroMulInt.toNNReal_neg_apply he hx]
  push_cast
  rfl

/-- The absolute norm of the prime ideal of a finite place `v` is greater than `1`. -/
theorem one_lt_absNorm_finitePlace (v : FinitePlace k) :
    1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

/-- At a finite place `v` with `1 < |b|_v`, the norm of the prime of `v` is at most `|b|_v`. -/
theorem log_absNorm_le_log_of_one_lt {v : FinitePlace k} {b : k} (hb : b ≠ 0) (hv : 1 < v b) :
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ Real.log (v b) := by
  obtain ⟨e, he⟩ := exists_finitePlace_apply_eq_absNorm_zpow v b hb
  have hN := one_lt_absNorm_finitePlace v
  have he1 : 1 ≤ e := by
    by_contra! h
    have := zpow_le_one_of_nonpos₀ hN.le (by omega : e ≤ 0)
    rw [← he] at this
    linarith
  have he1' : (1 : ℝ) ≤ e := by exact_mod_cast he1
  rw [he, Real.log_zpow]
  nlinarith [Real.log_pos hN]

/-- The finite places at which `b` is large cost at most its height: if `1 < |b|_v` on a finite set
`T` of finite places, then `∑_{v ∈ T} log N(v) ≤ h(b)`. -/
theorem sum_log_absNorm_le_logHeight₁_of_one_lt {b : k} (hb : b ≠ 0) {T : Finset (FinitePlace k)}
    (hT : ∀ v ∈ T, 1 < v b) :
    ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ logHeight₁ b := by
  classical
  have hfs : (Function.mulSupport fun v : FinitePlace k ↦ v b).Finite :=
    FinitePlace.hasFiniteMulSupport hb
  set s := hfs.toFinset ∪ T
  have hsub : Function.mulSupport (fun v : FinitePlace k ↦ max (v b) 1) ⊆
      (s : Set (FinitePlace k)) := by
    intro v hv
    apply Finset.mem_union_left
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro h
    apply hv
    simp only [h, max_self]
  have hA : 1 ≤ ∏ v : InfinitePlace k, max (v b) 1 ^ v.mult :=
    Finset.one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  rw [logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq b,
    finprod_eq_finsetProd_of_mulSupport_subset _ hsub, Real.log_mul (zero_lt_one.trans_le hA).ne'
      (Finset.prod_pos fun v _ ↦ zero_lt_one.trans_le (le_max_right _ _)).ne',
    Real.log_prod (s := s) fun v _ ↦ (zero_lt_one.trans_le (le_max_right _ _)).ne']
  calc ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
      ≤ ∑ v ∈ T, Real.log (max (v b) 1) := Finset.sum_le_sum fun v hv ↦
        (log_absNorm_le_log_of_one_lt hb (hT v hv)).trans
          (Real.log_le_log (zero_lt_one.trans (hT v hv)) (le_max_left _ _))
    _ ≤ ∑ v ∈ s, Real.log (max (v b) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun _ _ _ ↦ Real.log_nonneg (le_max_right _ _)
    _ ≤ _ := le_add_of_nonneg_left (Real.log_nonneg hA)

end MinimalSum

open MinimalSum in
/-- The finite support of a scalar costs at most twice its height: for `b ≠ 0` and a finite set
`T` of finite places with `|b|_v ≠ 1` on `T`, `∑_{v ∈ T} log N(v) ≤ 2 h(b)`. -/
theorem sum_log_absNorm_le_two_mul_logHeight₁ {b : k} (hb : b ≠ 0) (T : Finset (FinitePlace k))
    (hT : ∀ v ∈ T, v b ≠ 1) :
    ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ 2 * logHeight₁ b := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not T (fun v ↦ 1 < v b), two_mul]
  refine add_le_add
    (sum_log_absNorm_le_logHeight₁_of_one_lt hb fun v hv ↦ (Finset.mem_filter.1 hv).2) ?_
  refine (sum_log_absNorm_le_logHeight₁_of_one_lt (inv_ne_zero hb) fun v hv ↦ ?_).trans_eq
    (logHeight₁_inv b)
  rw [Finset.mem_filter] at hv
  have hpos : 0 < v b := by
    rw [FinitePlace.coe_apply]
    exact (AbsoluteValue.pos_iff v.val).2 hb
  rw [FinitePlace.coe_apply, map_inv₀, ← FinitePlace.coe_apply]
  exact (one_lt_inv₀ hpos).2 ((not_lt.1 hv.2).lt_of_ne (hT v hv.1))

namespace MinimalSum

section Decomposition

open scoped Classical

/-- The finite places at which `x` has absolute value different from `1` (empty for `x = 0`). -/
noncomputable def placesNeOne (x : k) : Finset (FinitePlace k) :=
  if hx : x = 0 then ∅ else
    Set.Finite.toFinset (s := Function.mulSupport fun w : FinitePlace k ↦ w x)
      (FinitePlace.hasFiniteMulSupport hx)

/-- For `x ≠ 0`, a finite place `v` lies in `placesNeOne x` if and only if `v x ≠ 1`. -/
theorem mem_placesNeOne {x : k} (hx : x ≠ 0) {v : FinitePlace k} :
    v ∈ placesNeOne x ↔ v x ≠ 1 := by
  rw [placesNeOne, dite_eq_right hx]
  exact (Set.Finite.mem_toFinset _).trans Function.mem_mulSupport

/-- For a nonnegative function, the sum over `A ∪ B` is at most the sum over `A` plus the sum over
`B`. -/
theorem sum_union_le_of_nonneg {α : Type*} {A B : Finset α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ A ∪ B, f a ≤ ∑ a ∈ A, f a + ∑ a ∈ B, f a := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hf a)

/-- For a nonnegative function, the sum over `s.biUnion t` is at most the sum over `i ∈ s` of the
sums over `t i`. -/
theorem sum_biUnion_le_of_nonneg {α ι : Type*} (s : Finset ι) (t : ι → Finset α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hf).trans (by linarith)

/-- The logarithmic height of `a / b` is at most the sum of the logarithmic heights of `a` and `b`.
-/
theorem logHeight₁_div_le (a b : k) : logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le a b⁻¹).trans (by rw [logHeight₁_inv])

/-- The constant of Lemma 2.2 at `r` terms. -/
noncomputable def lemma22Const (k : Type) [Field k] [NumberField k] (r : ℕ) : ℝ :=
  2 ^ ((16 * (2 * r + 2)) ^ (3 * r + 37) * (Nat.log 2 (finrank ℚ k + 1) + 1) ^ 3 : ℕ)

/-- The constant `lemma22Const k r` is monotone in `r`. -/
theorem lemma22Const_mono {r m : ℕ} (h : r ≤ m) : lemma22Const k r ≤ lemma22Const k m := by
  unfold lemma22Const
  gcongr
  · norm_num
  · omega

/-- The bound on the ratios on a terminal support, for coefficients of height `≤ W`. -/
noncomputable def terminalBound (k : Type) [Field k] [NumberField k] (S₀ : Finset (FinitePlace k))
    (m : ℕ) (W : ℝ) : ℝ :=
  2 * ((finrank ℚ k : ℝ) * lemma22Const k m *
      (1 + abs (Real.log |(discr k : ℝ)|) +
        (∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + 2 * m * W) / finrank ℚ k)
      + finrank ℚ k * Real.log m) + 2 * W

/-- The bound `terminalBound k S₀ m W` is monotone in `W`. -/
theorem terminalBound_mono (S₀ : Finset (FinitePlace k)) (m : ℕ) {W W' : ℝ} (h : W ≤ W') :
    terminalBound k S₀ m W ≤ terminalBound k S₀ m W' := by
  unfold terminalBound
  have : 0 ≤ lemma22Const k m := by unfold lemma22Const; positivity
  gcongr

/-- The height of a hyperplane of Lemma 2.2 at `m` terms, plus the cost `d log 2` of `1 - y`. -/
noncomputable def splitIncrement (k : Type) [Field k] [NumberField k] (m : ℕ) : ℝ :=
  finrank ℚ k * (4 ^ m * ((m : ℝ) + 1) ^ 2 + Real.log 2)

/-- The increment `splitIncrement k m` is nonnegative. -/
theorem splitIncrement_nonneg (m : ℕ) : 0 ≤ splitIncrement k m := by
  unfold splitIncrement
  positivity

/-- **One node of the recursion.** For a vanishing sum `∑ bᵢ zᵢ = 0` of `S₀`-units with `bᵢ₀ ≠ 0`,
either all ratios on the support of `b` are bounded, or there is a row `Y` with `Yᵢ₀ = 0`,
`Yᵢ₁ = 1` for some `i₁` in the support, `∑ Yᵢ bᵢ zᵢ = 0`, and every `Yᵢ` of small height. -/
theorem node_dichotomy (hSub : schmidt_subspace_effective) (S₀ : Finset (FinitePlace k)) {m : ℕ}
    (z : Fin m → k) (hz : ∀ i, IsSUnit S₀ (z i)) (W : ℝ) (b : Fin m → k)
    (hb : ∑ i, b i * z i = 0) (hbh : ∀ i, logHeight₁ (b i) ≤ W) (i0 : Fin m) (hi0 : b i0 ≠ 0) :
    (∀ i j, b i ≠ 0 → b j ≠ 0 → logHeight₁ (z i / z j) ≤ terminalBound k S₀ m W) ∨
      ∃ Y : Fin m → k, ∑ i, Y i * b i * z i = 0 ∧
        (∀ i, logHeight₁ (Y i) ≤ finrank ℚ k * (4 ^ m * ((m : ℝ) + 1) ^ 2)) ∧ Y i0 = 0 ∧
        ∃ i1, b i1 ≠ 0 ∧ Y i1 = 1 := by
  set s := Finset.univ.filter fun i ↦ b i ≠ 0 with hs
  set s' := s.erase i0 with hs'
  set r := s'.card with hr
  let e : Fin r ≃ s' := s'.equivFin.symm
  have hz0 : ∀ i, z i ≠ 0 := fun i ↦ (hz i).1
  have hc : b i0 * z i0 ≠ 0 := mul_ne_zero hi0 (hz0 i0)
  have hi0s : i0 ∈ s := by simpa [hs] using hi0
  have hs's : ∀ i ∈ s', b i ≠ 0 := fun i hi ↦ by
    simpa [hs] using Finset.mem_of_mem_erase hi
  have he : ∀ t, b (e t) ≠ 0 := fun t ↦ hs's _ (e t).2
  have hcard_s : s.card ≤ m := (Finset.card_filter_le _ _).trans (by simp)
  have hrm : r ≤ m := (Finset.card_erase_le).trans hcard_s
  have hW : 0 ≤ W := (zero_le_logHeight₁ _).trans (hbh i0)
  have hsum_e : ∀ f : Fin m → k, ∑ t, f (e t) = ∑ i ∈ s', f i := by
    intro f
    rw [← Finset.sum_coe_sort s']
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hs'sum : ∑ i ∈ s', b i * z i = -(b i0 * z i0) := by
    have h1 : ∑ i ∈ s, b i * z i = ∑ i, b i * z i := by
      rw [hs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp_all
    have h2 := Finset.add_sum_erase s (fun i ↦ b i * z i) hi0s
    rw [h1, hb] at h2
    linear_combination h2
  set x : Fin r → k := fun t ↦ -(b (e t) * z (e t)) / (b i0 * z i0) with hx
  have hxsum : ∑ t, x t = 1 := by
    have := hsum_e fun i ↦ b i * z i
    simp only [hx, ← Finset.sum_div, Finset.sum_neg_distrib, this, hs'sum, neg_neg, div_self hc]
  set S := S₀ ∪ s.biUnion fun i ↦ placesNeOne (b i) with hS
  have hxS : ∀ t, IsSUnit S (x t) := by
    intro t
    refine ⟨div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (he t) (hz0 _))) hc, fun v hv ↦ ?_⟩
    simp only [hS, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hv
    have hvb : ∀ i ∈ s, v (b i) = 1 := fun i hi ↦ by
      by_contra h
      exact hv.2 i hi ((mem_placesNeOne (by simpa [hs] using hi)).mpr h)
    have hvz : ∀ i, v (z i) = 1 := fun i ↦ (hz i).2 v hv.1
    simp [hx, hvz, hvb _ hi0s, hvb _ (Finset.mem_of_mem_erase (e t).2)]
  have hlog : ∀ v : FinitePlace k, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun v ↦ Real.log_natCast_nonneg _
  have hSsum : ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      ∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + 2 * m * W := by
    refine (sum_union_le_of_nonneg hlog).trans ?_
    suffices h : ∑ v ∈ s.biUnion fun i ↦ placesNeOne (b i),
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ 2 * m * W by linarith
    refine (sum_biUnion_le_of_nonneg _ _ hlog).trans ?_
    calc ∑ i ∈ s, ∑ v ∈ placesNeOne (b i), Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
        ≤ ∑ i ∈ s, 2 * W := Finset.sum_le_sum fun i hi ↦ by
          have hbi : b i ≠ 0 := by simpa [hs] using hi
          exact (sum_log_absNorm_le_two_mul_logHeight₁ hbi _
            fun v hv ↦ (mem_placesNeOne hbi).mp hv).trans (by linarith [hbh i])
      _ = s.card * (2 * W) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (2 * W) := by gcongr
      _ = 2 * m * W := by ring
  have hd : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rcases logHeight_lt_or_exists_hyperplane hSub S hxS hxsum with h1 | ⟨y, hy0, hyx, hyh⟩
  · left
    intro i j hi hj
    have hB : (1 : ℝ) ≤ 1 + abs (Real.log |(discr k : ℝ)|) +
        (∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + 2 * m * W) / finrank ℚ k := by
      have : 0 ≤ (∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + 2 * m * W) /
          finrank ℚ k := by
        have := Finset.sum_nonneg fun v (_ : v ∈ S₀) ↦ hlog v
        positivity
      linarith [abs_nonneg (Real.log |(discr k : ℝ)|)]
    have hK : 0 ≤ lemma22Const k r := by unfold lemma22Const; positivity
    have hLx : logHeight x ≤ finrank ℚ k * lemma22Const k m * (1 + abs (Real.log |(discr k : ℝ)|) +
        (∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + 2 * m * W) / finrank ℚ k) := by
      have h1' : logHeight x / finrank ℚ k < lemma22Const k r * (1 + Real.log |(discr k : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ k) := h1
      rw [div_lt_iff₀ hd] at h1'
      have hA : 1 + Real.log |(discr k : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ k ≤
          1 + abs (Real.log |(discr k : ℝ)|) +
            (∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + 2 * m * W) /
              finrank ℚ k := by
        gcongr
        exact le_abs_self _
      have := mul_le_mul_of_nonneg_left hA hK
      have := mul_le_mul_of_nonneg_right (lemma22Const_mono (k := k) hrm) (zero_le_one.trans hB)
      nlinarith
    have hlogr : Real.log r ≤ Real.log m := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hrm)
    have ht : ∀ i, b i ≠ 0 → logHeight₁ (b i * z i / (b i0 * z i0)) ≤
        logHeight x + finrank ℚ k * Real.log r := by
      intro i hi
      by_cases hii : i = i0
      · subst hii
        rw [div_self hc, logHeight₁_one]
        exact add_nonneg (logHeight_nonneg x)
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg r))
      · have his : i ∈ s' := Finset.mem_erase.mpr ⟨hii, by simpa [hs] using hi⟩
        have hxt : x (e.symm ⟨i, his⟩) = -(b i * z i / (b i0 * z i0)) := by
          simp [hx, neg_div]
        rw [← neg_neg (b i * z i / (b i0 * z i0)), logHeight₁_neg, ← hxt]
        exact logHeight₁_le_logHeight_add_of_sum_eq_one hxsum _
    have hzij : z i / z j = (b i * z i / (b i0 * z i0)) / (b j * z j / (b i0 * z i0)) *
        (b j / b i) := by
      rw [div_div_div_cancel_right₀ hc]
      field_simp [hz0 i, hz0 j, hi, hj]
    rw [hzij]
    refine (logHeight₁_mul_le _ _).trans ?_
    unfold terminalBound
    linarith [ht i hi, ht j hj, hbh i, hbh j, mul_le_mul_of_nonneg_left hlogr hd.le,
      logHeight₁_div_le (b i * z i / (b i0 * z i0)) (b j * z j / (b i0 * z i0)),
      logHeight₁_div_le (b j) (b i)]
  · right
    obtain ⟨t1, ht1⟩ := Function.ne_iff.mp hy0
    simp only [Pi.zero_apply] at ht1
    refine ⟨fun i ↦ if h : i ∈ s' then y (e.symm ⟨i, h⟩) / y t1 else 0, ?_, ?_, ?_,
      e t1, he t1, ?_⟩
    · have hsub : ∑ i, (if h : i ∈ s' then y (e.symm ⟨i, h⟩) / y t1 else 0) * b i * z i =
          ∑ i ∈ s', (if h : i ∈ s' then y (e.symm ⟨i, h⟩) / y t1 else 0) * b i * z i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        simp [hi]
      rw [hsub, ← hsum_e]
      have hxe : ∀ t, b (e t) * z (e t) = -(b i0 * z i0) * x t := fun t ↦ by
        simp only [hx]
        rw [neg_div, mul_neg, neg_mul, neg_neg, mul_div_cancel₀ _ hc]
      simp only [Subtype.coe_eta, Finset.coe_mem, dite_true, Equiv.symm_apply_apply, mul_assoc,
        hxe]
      have hyx' : ∑ t, y t * x t = 0 := hyx
      calc ∑ t, y t / y t1 * (-(b i0 * z i0) * x t)
          = (-(b i0 * z i0) / y t1) * ∑ t, y t * x t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = 0 := by rw [hyx', mul_zero]
    · intro i
      dsimp only
      split_ifs with h
      · set t := e.symm ⟨i, h⟩
        rw [logHeight₁_div_eq_logHeight]
        have hcomp : ![y t, y t1] = y ∘ ![t, t1] := by
          ext u
          fin_cases u <;> rfl
        rw [hcomp]
        refine (logHeight_comp_le _ _).trans ?_
        have hyh' := (div_le_iff₀ hd).mp hyh
        refine hyh'.trans ?_
        rw [mul_comm]
        gcongr
        norm_num
      · rw [logHeight₁_zero]
        positivity
    · simp [hs']
    · simp [ht1]

omit [NumberField k] in
/-- Making a coordinate `i` in the support of `b` vanish lowers the size of the support. -/
theorem card_filter_mul_ne_zero_le {m n : ℕ} {b c : Fin m → k} {i : Fin m} (hi : b i ≠ 0)
    (hci : c i = 0) (h : (Finset.univ.filter fun j ↦ b j ≠ 0).card ≤ n + 1) :
    (Finset.univ.filter fun j ↦ c j * b j ≠ 0).card ≤ n := by
  have hsub : (Finset.univ.filter fun j ↦ c j * b j ≠ 0) ⊆
      (Finset.univ.filter fun j ↦ b j ≠ 0).erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_ne_zero_iff] at hj
    refine Finset.mem_erase.mpr ⟨?_, by simpa using hj.2⟩
    rintro rfl
    exact hj.1 hci
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simpa using hi)] at this
  omega

/-- The splitting recursion, by induction on the size `n` of the support. -/
theorem exists_terminal_decomposition_aux (hSub : schmidt_subspace_effective)
    (S₀ : Finset (FinitePlace k)) {m : ℕ} (z : Fin m → k) (hz : ∀ i, IsSUnit S₀ (z i)) (n : ℕ) :
    ∀ (W : ℝ) (b : Fin m → k), (Finset.univ.filter fun i ↦ b i ≠ 0).card ≤ n →
      ∑ i, b i * z i = 0 → (∀ i, logHeight₁ (b i) ≤ W) →
        ∃ (N : ℕ) (β : Fin N → Fin m → k), (∀ κ, ∑ i, β κ i * z i = 0) ∧ ∑ κ, β κ = b ∧
          ∀ κ i j, β κ i ≠ 0 → β κ j ≠ 0 →
            logHeight₁ (z i / z j) ≤ terminalBound k S₀ m (W + n * splitIncrement k m) := by
  induction n with
  | zero =>
    intro W b hcard _ _
    have hb0 : b = 0 := by
      funext i
      simpa using Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
        (Finset.mem_univ i)
    exact ⟨0, fun _ ↦ 0, fun κ ↦ κ.elim0, by simp [hb0], fun κ ↦ κ.elim0⟩
  | succ n ih =>
    intro W b hcard hb hbh
    by_cases hb0 : b = 0
    · exact ⟨0, fun _ ↦ 0, fun κ ↦ κ.elim0, by simp [hb0], fun κ ↦ κ.elim0⟩
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hb0
    have hD := splitIncrement_nonneg (k := k) m
    rcases node_dichotomy hSub S₀ z hz W b hb hbh i0 hi0 with
      hterm | ⟨Y, hY, hYh, hYi0, i1, hi1, hYi1⟩
    · refine ⟨1, fun _ ↦ b, fun _ ↦ hb, by simp, fun _ i j hi hj ↦ ?_⟩
      refine (hterm i j hi hj).trans (terminalBound_mono S₀ m ?_)
      have : (0 : ℝ) ≤ (n + 1 : ℕ) * splitIncrement k m := by positivity
      linarith
    · have hcard1 : (Finset.univ.filter fun i ↦ Y i * b i ≠ 0).card ≤ n :=
        card_filter_mul_ne_zero_le hi0 hYi0 hcard
      have hcard2 : (Finset.univ.filter fun i ↦ (1 - Y i) * b i ≠ 0).card ≤ n :=
        card_filter_mul_ne_zero_le (c := fun i ↦ 1 - Y i) hi1 (sub_eq_zero.2 hYi1.symm) hcard
      have hY2 : ∑ i, (1 - Y i) * b i * z i = 0 := by
        have : ∑ i, (1 - Y i) * b i * z i = ∑ i, b i * z i - ∑ i, Y i * b i * z i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this, hb, hY, sub_zero]
      have hd0 : (0 : ℝ) ≤ finrank ℚ k * Real.log 2 := by positivity
      have hh1 : ∀ i, logHeight₁ (Y i * b i) ≤ W + splitIncrement k m := by
        intro i
        refine (logHeight₁_mul_le _ _).trans ?_
        unfold splitIncrement
        nlinarith [hYh i, hbh i]
      have hh2 : ∀ i, logHeight₁ ((1 - Y i) * b i) ≤ W + splitIncrement k m := by
        intro i
        refine (logHeight₁_mul_le _ _).trans ?_
        have h1 := logHeight₁_sub_le (1 : k) (Y i)
        rw [NumberField.totalWeight_eq_finrank, logHeight₁_one] at h1
        unfold splitIncrement
        nlinarith [hYh i, hbh i]
      obtain ⟨N₁, β₁, hβ₁, hsum₁, hrat₁⟩ := ih (W + splitIncrement k m) (fun i ↦ Y i * b i) hcard1
        (by simpa using hY) hh1
      obtain ⟨N₂, β₂, hβ₂, hsum₂, hrat₂⟩ := ih (W + splitIncrement k m) (fun i ↦ (1 - Y i) * b i)
        hcard2 (by simpa using hY2) hh2
      have hW : W + splitIncrement k m + n * splitIncrement k m =
          W + (n + 1 : ℕ) * splitIncrement k m := by push_cast; ring
      rw [hW] at hrat₁ hrat₂
      refine ⟨N₁ + N₂, Fin.append β₁ β₂, fun κ ↦ ?_, ?_, fun κ ↦ ?_⟩
      · refine Fin.addCases (fun κ ↦ ?_) (fun κ ↦ ?_) κ
        · simpa using hβ₁ κ
        · simpa using hβ₂ κ
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, hsum₁, hsum₂]
        funext i
        simp only [Pi.add_apply]
        ring
      · refine Fin.addCases (fun κ ↦ ?_) (fun κ ↦ ?_) κ
        · simpa using hrat₁ κ
        · simpa using hrat₂ κ

/-- For `1 ≤ x`, `log 2 ≤ x log (2x)`. -/
theorem log_two_le_mul_log_two_mul {x : ℝ} (hx : 1 ≤ x) : Real.log 2 ≤ x * Real.log (2 * x) := by
  have hlog2m : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
  have h0 : 0 ≤ Real.log (2 * x) := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  exact hlog2m.trans (le_mul_of_one_le_left h0 hx)

/-- For `1 ≤ x`, `log (16 (2x + 2)) ≤ 6 log (2x)`. -/
theorem log_sixteen_mul_two_mul_add_two_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log (16 * (2 * x + 2)) ≤ 6 * Real.log (2 * x) := by
  have hle : (16 * (2 * x + 2) : ℝ) ≤ 64 * x := by nlinarith
  calc Real.log (16 * (2 * x + 2)) ≤ Real.log (64 * x) := Real.log_le_log (by positivity) hle
    _ ≤ 6 * Real.log (2 * x) := by
        rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith),
          show (64:ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
        push_cast
        linarith [Real.log_nonneg hx]

/-- For `1 ≤ m` and `0 ≤ s`, `(3m + 37) log (16 (2m + 2)) + 3 log (L + 1)` is at most
`(240 (L + 1) ^ 3 + s + 6) m log (2m)`. -/
theorem mul_log_add_three_mul_log_le (L m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    (3 * (m:ℝ) + 37) * Real.log (16 * (2 * m + 2)) + 3 * Real.log ((L:ℝ) + 1) ≤
      (240 * ((L:ℝ) + 1) ^ 3 + s + 6) * m * Real.log (2 * m) := by
  set mr : ℝ := (m:ℝ) with hmr
  have hm1 : 1 ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2m : Real.log 2 ≤ Real.log (2 * mr) := Real.log_le_log (by norm_num) (by linarith)
  have hT0 : 0 ≤ mr * Real.log (2 * mr) := mul_nonneg (by linarith) (by linarith)
  have hP := log_two_le_mul_log_two_mul hm1
  have hlogB := log_sixteen_mul_two_mul_add_two_le hm1
  have hlogBnn : 0 ≤ Real.log (16 * (2 * mr + 2)) := by
    apply Real.log_nonneg
    nlinarith
  have hA : (3 * mr + 37) * Real.log (16 * (2 * mr + 2)) ≤ 240 * mr * Real.log (2 * mr) :=
    (mul_le_mul (by linarith : 3 * mr + 37 ≤ 40 * mr) hlogB hlogBnn (by linarith)).trans_eq
      (by ring)
  have hB : 3 * Real.log ((L:ℝ) + 1) ≤ 3 * ((L:ℝ) + 1) := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (L:ℝ) + 1 by positivity)]
  have hL1 : (1:ℝ) ≤ (L:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hQ3L : ((L:ℝ) + 1) ≤ ((L:ℝ) + 1) ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have hlog2lb : (0.6:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set P : ℝ := mr * Real.log (2 * mr) with hPdef
  have hPeq : 240 * mr * Real.log (2 * mr) = 240 * P := by
    rw [hPdef]
    ring
  have hprod : Real.log 2 * (L:ℝ) ≤ P * (((L:ℝ) + 1) ^ 3 - 1) :=
    mul_le_mul hP (by linarith [hQ3L]) (Nat.cast_nonneg (α := ℝ) L) hT0
  have hkey2 : 3 * ((L:ℝ) + 1) ≤ 240 * (P * (((L:ℝ) + 1) ^ 3 - 1)) + 6 * P := by
    nlinarith [hprod, hP, hlog2lb, Nat.cast_nonneg (α := ℝ) L]
  have hexpand : (240 * ((L:ℝ) + 1) ^ 3 + s + 6) * mr * Real.log (2 * mr)
      = 240 * ((L:ℝ) + 1) ^ 3 * P + s * P + 6 * P := by
    rw [hPdef]
    ring
  rw [hexpand]
  nlinarith [hPeq, hkey2, mul_nonneg hs hT0, hA, hB]

/-- The logarithm of `2 ^ ((16 (2m + 2)) ^ (3m + 37) (L + 1) ^ 3)` is at most
`exp ((240 (L + 1) ^ 3 + K / log 2 + 6) m log (2m))`. -/
theorem log_two_pow_le_exp (L m : ℕ) (hm : 1 ≤ m) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    Real.log ((2:ℝ) ^ ((16 * (2 * m + 2)) ^ (3 * m + 37) * (L + 1) ^ 3 : ℕ)) ≤
      Real.exp ((240 * ((L:ℝ) + 1) ^ 3 + K₁ / Real.log 2 + 6) * m * Real.log (2 * m)) := by
  set mr : ℝ := (m:ℝ) with hmr
  have hm0 : 0 ≤ mr := by rw [hmr]; positivity
  have hlog2le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set Nexp : ℕ := (16 * (2 * m + 2)) ^ (3 * m + 37) * (L + 1) ^ 3 with hNexp
  have hNexpcast : (Nexp : ℝ) = (16*(2*mr+2))^(3*m+37) * ((L:ℝ)+1)^3 := by
    rw [hNexp, hmr]
    push_cast
    ring
  clear_value Nexp
  clear hNexp
  have hNexppos : 0 < (Nexp:ℝ) := by
    rw [hNexpcast]
    have hb : (0:ℝ) < 16*(2*mr+2) := by nlinarith
    exact mul_pos (pow_pos hb _) (by positivity)
  have hlogNexp : Real.log (Nexp : ℝ) ≤
      (240 * ((L:ℝ) + 1) ^ 3 + K₁ / Real.log 2 + 6) * mr * Real.log (2 * mr) := by
    rw [hNexpcast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    exact mul_log_add_three_mul_log_le L m hm (div_nonneg hK₁.le (Real.log_pos (by norm_num)).le)
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right hNexppos.le hlog2le1).trans
    ((Real.log_le_iff_le_exp hNexppos).1 hlogNexp)

/-- For `1 ≤ m`, `m d (4 ^ m (m + 1) ^ 2 + log 2) ≤ 8 d m ^ 3 4 ^ m`. -/
theorem mul_mul_four_pow_add_log_two_le (d m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * ((d:ℝ) * ((4:ℝ) ^ m * ((m:ℝ) + 1) ^ 2 + Real.log 2)) ≤
      8 * (d:ℝ) * (m:ℝ) ^ 3 * (4:ℝ) ^ m := by
  set mr : ℝ := (m:ℝ) with hmr
  have hm1 : 1 ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hm0 : 0 ≤ mr := by linarith
  have hlog2le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsq : ((m:ℝ)+1)^2 ≤ 4*mr^2 := by rw [hmr]; nlinarith [hm1]
  have hlog2b : Real.log 2 ≤ 4*mr^2 := by nlinarith [hlog2le1, hm1]
  have h4m : (1:ℝ) ≤ (4:ℝ)^m := one_le_pow₀ (by norm_num)
  have hinner : (4:ℝ)^m * ((m:ℝ)+1)^2 + Real.log 2 ≤ 8*mr^2*(4:ℝ)^m := by
    have h1 : (4:ℝ)^m * ((m:ℝ)+1)^2 ≤ (4:ℝ)^m * (4*mr^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith [h1, hlog2b, h4m, sq_nonneg mr]
  calc mr * ((d:ℝ) * ((4:ℝ)^m * ((m:ℝ)+1)^2 + Real.log 2))
      ≤ mr * ((d:ℝ) * (8*mr^2*(4:ℝ)^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg d)) hm0
    _ = 8*(d:ℝ)*mr^3*(4:ℝ)^m := by ring

/-- If `m R ≤ 8 d m ^ 3 4 ^ m`, the factor of the terminal bound is at most
`(2 d (1 + |a|) + 2 c₀ + 6 + 50 d) 4 ^ m m ^ 4`. -/
theorem sum_le_mul_four_pow_mul_pow_four (d m : ℕ) (hd : 0 < d) (hm : 1 ≤ m) (a : ℝ) {c₀ R : ℝ}
    (hc₀ : 0 ≤ c₀) (hmR : (m : ℝ) * R ≤ 8 * (d : ℝ) * (m : ℝ) ^ 3 * (4 : ℝ) ^ m) :
    2*(d:ℝ)*(1+|a|) + 2*c₀ + 4*(m:ℝ)*(1+(m:ℝ)*R) + 2*(d:ℝ)*Real.log (m:ℝ) + 2*(1+(m:ℝ)*R)
      ≤ (2*(d:ℝ)*(1+|a|) + 2*c₀ + 6 + 50*(d:ℝ)) * (4:ℝ) ^ m * (m:ℝ) ^ 4 := by
  set mr : ℝ := (m:ℝ) with hmr
  have hm1 : 1 ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  set G : ℝ := (4:ℝ)^m with hG
  have hG1 : (1:ℝ) ≤ G := by rw [hG]; exact one_le_pow₀ (by norm_num)
  have hGnn : 0 ≤ G := by linarith
  have hmrG : mr ≤ G := by
    rw [hG, hmr]
    calc (m:ℝ) ≤ 2^m := by exact_mod_cast Nat.lt_pow_self (by norm_num) |>.le
      _ ≤ 4^m := by gcongr; norm_num
  have hmr4 : (1:ℝ) ≤ mr^4 := one_le_pow₀ hm1
  have hGmr4 : (1:ℝ) ≤ G * mr^4 := by nlinarith [hG1, hmr4]
  have hlogmr_le : Real.log mr ≤ mr := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < mr by linarith)]
  have t1 : 2*(d:ℝ)*(1+|a|) ≤ 2*(d:ℝ)*(1+|a|) * (G*mr^4) :=
    le_mul_of_one_le_right (by positivity) hGmr4
  have t2 : 2*c₀ ≤ 2*c₀ * (G*mr^4) :=
    le_mul_of_one_le_right (by linarith) hGmr4
  have hmle : mr ≤ G*mr^4 := le_trans hmrG (le_mul_of_one_le_right hGnn hmr4)
  have t3a : 4*mr ≤ 4 * (G*mr^4) := by linarith
  have t3b : 4*mr^2*R ≤ 32*(d:ℝ) * (G*mr^4) := by
    linarith [mul_le_mul_of_nonneg_left hmR (by linarith : (0:ℝ) ≤ 4*mr)]
  have h2d : (0:ℝ) ≤ 2*(d:ℝ) := by linarith
  have t4 : 2*(d:ℝ)*Real.log mr ≤ 2*(d:ℝ) * (G*mr^4) := by
    linarith [mul_le_mul_of_nonneg_left hlogmr_le h2d, mul_le_mul_of_nonneg_left hmle h2d]
  have t5a : (2:ℝ) ≤ 2 * (G*mr^4) := by linarith [hGmr4]
  have t5b : 2*mr*R ≤ 16*(d:ℝ) * (G*mr^4) := by
    have hX : (0:ℝ) ≤ 8*(d:ℝ)*mr^3*G :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) 3)) hGnn
    linarith [mul_le_mul_of_nonneg_left hm1 hX]
  linarith [t1, t2, t3a, t3b, t4, t5a, t5b]

/-- For `0 < K` and `1 ≤ m`, `log (K 4 ^ m m ^ 4) ≤ (240 (L + 1) ^ 3 + K / log 2 + 6) m log 2m`. -/
theorem log_mul_four_pow_mul_pow_four_le (L m : ℕ) (hm : 1 ≤ m) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    Real.log (K₁ * (4:ℝ) ^ m * (m:ℝ) ^ 4) ≤
      (240 * ((L:ℝ) + 1) ^ 3 + K₁ / Real.log 2 + 6) * m * Real.log (2 * m) := by
  set mr : ℝ := (m:ℝ) with hmr
  have hm1 : 1 ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hmrpos : (0:ℝ) < mr := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2m : Real.log 2 ≤ Real.log (2 * mr) := Real.log_le_log (by norm_num) (by linarith)
  have hP := log_two_le_mul_log_two_mul hm1
  set G : ℝ := (4:ℝ)^m with hG
  have hGpos : (0:ℝ) < G := by rw [hG]; positivity
  have hlogG : Real.log G = mr * Real.log 4 := by rw [hG, Real.log_pow, ← hmr]
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hK₁) (ne_of_gt hGpos))
      (pow_ne_zero 4 (ne_of_gt hmrpos)),
      Real.log_mul (ne_of_gt hK₁) (ne_of_gt hGpos), hlogG, Real.log_pow]
  have hlogK₁ : Real.log K₁ ≤ K₁ := by linarith [Real.log_le_sub_one_of_pos hK₁]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hmrlog4 : mr * Real.log 4 ≤ 2 * (mr * Real.log (2*mr)) := by
    rw [hlog4, hmr]
    have heq : (m:ℝ) * (2 * Real.log 2) = 2 * ((m:ℝ) * Real.log 2) := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc (m:ℝ) * Real.log 2 ≤ (m:ℝ) * Real.log (2*(m:ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2m (by positivity)
      _ = mr * Real.log (2*mr) := by rw [hmr]
  have h4logmr : (4:ℝ) * Real.log mr ≤ 4 * (mr * Real.log (2*mr)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc Real.log mr ≤ Real.log (2*mr) := Real.log_le_log hmrpos (by linarith)
      _ = 1 * Real.log (2*mr) := by ring
      _ ≤ mr * Real.log (2*mr) := mul_le_mul_of_nonneg_right hm1 (by linarith [hlog2m])
  have hK₁bound : Real.log K₁ ≤ (K₁ / Real.log 2) * (mr * Real.log (2*mr)) := by
    have h2 : K₁ = (K₁ / Real.log 2) * Real.log 2 := by field_simp
    have h3 : (K₁ / Real.log 2) * Real.log 2 ≤ (K₁ / Real.log 2) * (mr * Real.log (2*mr)) :=
      mul_le_mul_of_nonneg_left hP (div_nonneg hK₁.le hlog2pos.le)
    linarith
  have hCexp : (240*((L:ℝ)+1)^3 + K₁ / Real.log 2 + 6) * mr * Real.log (2*mr) =
      (240*((L:ℝ)+1)^3 + K₁ / Real.log 2 + 6) * (mr * Real.log (2*mr)) := by ring
  rw [hCexp]
  have hLterm : (0:ℝ) ≤ 240*((L:ℝ)+1)^3 * (mr * Real.log (2*mr)) :=
    mul_nonneg (by positivity) (mul_nonneg hmrpos.le (by linarith))
  have hrhs : (240*((L:ℝ)+1)^3 + K₁ / Real.log 2 + 6) * (mr * Real.log (2*mr))
      = 240*((L:ℝ)+1)^3 * (mr * Real.log (2*mr)) + (K₁ / Real.log 2) * (mr * Real.log (2*mr))
        + 2 * (mr * Real.log (2*mr)) + 4 * (mr * Real.log (2*mr)) := by ring
  rw [hrhs]
  push_cast
  linarith [hLterm, hK₁bound, hmrlog4, h4logmr]

/-- For `1 ≤ N` and `1 ≤ V`, the terminal bound is at most
`V N (2 d (1 + |a|) + 2 c₀ + 4 m (1 + m R) + 2 d log m + 2 (1 + m R))`. -/
theorem terminal_bound_le_mul (d : ℕ) (hd : 0 < d) (a : ℝ) {c₀ mr R N V : ℝ} (hc₀ : 0 ≤ c₀)
    (hm0 : 0 ≤ mr) (hlogm : 0 ≤ Real.log mr) (hRnn : 0 ≤ R) (hNge : 1 ≤ N) (hV : 1 ≤ V) :
    2 * ((d : ℝ) * N * (1 + |a| + (c₀ + 2 * mr * (V + mr * R)) / d) + (d:ℝ) * Real.log mr)
        + 2 * (V + mr * R)
      ≤ V * (N * (2*(d:ℝ)*(1+|a|) + 2*c₀ + 4*mr*(1+mr*R) + 2*(d:ℝ)*Real.log mr
          + 2*(1+mr*R))) := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have habs : 0 ≤ |a| := abs_nonneg a
  have key : (d:ℝ) * N * (1 + |a| + (c₀ + 2 * mr * (V + mr * R)) / d)
      = (d:ℝ) * N * (1 + |a|) + N * (c₀ + 2 * mr * (V + mr * R)) := by
    field_simp
  rw [key]
  have hV1 : 0 ≤ V - 1 := by linarith
  have hN1 : 0 ≤ N - 1 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hVN1 : 0 ≤ V * N - 1 := by nlinarith
  have hV0 : (0:ℝ) ≤ V := by linarith
  nlinarith [
    mul_nonneg hV1 (mul_nonneg hN0 hdR.le),
    mul_nonneg hV1 (mul_nonneg (mul_nonneg hN0 hdR.le) habs),
    mul_nonneg hV1 (mul_nonneg hN0 hc₀),
    mul_nonneg hV1 (mul_nonneg (mul_nonneg hN0 (mul_nonneg hm0 hm0)) hRnn),
    mul_nonneg hVN1 (mul_nonneg hdR.le hlogm),
    mul_nonneg hN1 hV0,
    mul_nonneg hVN1 (mul_nonneg hm0 hRnn)]

/-- If `log N ≤ exp T`, `Q ≤ exp T` and `log 2 ≤ s`, then `N Q ≤ exp (exp (T + s))`. -/
theorem mul_le_exp_exp_of_log_le {N Q T s : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (hlogN : Real.log N ≤ Real.exp T) (hQT : Q ≤ Real.exp T) (hs : Real.log 2 ≤ s) :
    N * Q ≤ Real.exp (Real.exp (T + s)) := by
  have hlogQ : Real.log Q ≤ T := (Real.log_le_iff_le_exp hQ).2 hQT
  have h2 : (2:ℝ) ≤ Real.exp s :=
    (Real.exp_log (by norm_num : (0:ℝ) < 2)).ge.trans (Real.exp_le_exp.mpr hs)
  rw [← Real.exp_log (mul_pos hN hQ), Real.exp_le_exp, Real.log_mul hN.ne' hQ.ne', Real.exp_add]
  linarith [hlogQ, Real.add_one_le_exp T, mul_le_mul_of_nonneg_left h2 (Real.exp_pos T).le]

/-- The arithmetic of the constants: the terminal bound after `m` splits is
`≤ V exp (exp (C m log (2m)))`. -/
theorem terminal_bound_le_exp_exp (d L : ℕ) (hd : 0 < d) (a c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ V : ℝ, 1 ≤ V →
      2 * ((d : ℝ) * (2 : ℝ) ^ ((16 * (2 * m + 2)) ^ (3 * m + 37) * (L + 1) ^ 3 : ℕ) *
            (1 + |a| + (c₀ + 2 * m * (V + m * (d * (4 ^ m * ((m : ℝ) + 1) ^ 2 + Real.log 2)))) / d)
          + d * Real.log m)
        + 2 * (V + m * (d * (4 ^ m * ((m : ℝ) + 1) ^ 2 + Real.log 2)))
        ≤ V * Real.exp (Real.exp (C * m * Real.log (2 * m))) := by
  have hdle : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  set K₁ : ℝ := 2*(d:ℝ)*(1+|a|) + 2*c₀ + 6 + 50*(d:ℝ)
  have hK₁pos : 1 ≤ K₁ := by
    have h2 : (0:ℝ) ≤ 2*(d:ℝ)*(1+|a|) := by positivity
    have h3 : (0:ℝ) ≤ 2*c₀ := by linarith
    nlinarith [hdle, h2, h3]
  have hKpos : (0:ℝ) < K₁ := by linarith
  refine ⟨240*((L:ℝ)+1)^3 + K₁ / Real.log 2 + 7, by positivity, fun m hm V hV ↦ ?_⟩
  set mr : ℝ := (m:ℝ) with hmr
  have hm1 : 1 ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hm0 : 0 ≤ mr := by linarith
  have hmrpos : (0:ℝ) < mr := by linarith
  have hlogm : 0 ≤ Real.log mr := Real.log_nonneg hm1
  set T' : ℝ := (240*((L:ℝ)+1)^3 + K₁ / Real.log 2 + 6) * mr * Real.log (2 * mr) with hT'
  set R : ℝ := (d:ℝ) * ((4:ℝ) ^ m * ((m:ℝ) + 1) ^ 2 + Real.log 2) with hR
  have hRnn : 0 ≤ R := by rw [hR]; positivity
  set N : ℝ := (2:ℝ) ^ ((16 * (2 * m + 2)) ^ (3 * m + 37) * (L + 1) ^ 3 : ℕ) with hN
  have hNge : (1:ℝ) ≤ N := by rw [hN]; exact one_le_pow₀ (by norm_num)
  have hNpos : 0 < N := by linarith
  have hQpos : (0:ℝ) < 2*(d:ℝ)*(1+|a|) + 2*c₀ + 4*mr*(1+mr*R) + 2*(d:ℝ)*Real.log mr
      + 2*(1+mr*R) := by
    have : (0:ℝ) ≤ 4*mr*(1+mr*R) := by positivity
    have hmRnn : (0:ℝ) ≤ mr*R := mul_nonneg hm0 hRnn
    have hge2 : (2:ℝ) ≤ 2*(1+mr*R) := by nlinarith [hmRnn]
    have hda : (0:ℝ) ≤ 2*(d:ℝ)*(1+|a|) := by positivity
    have hc : (0:ℝ) ≤ 2*c₀ := by linarith
    have hdl : (0:ℝ) ≤ 2*(d:ℝ)*Real.log mr := mul_nonneg (by linarith) hlogm
    linarith
  have hKGMpos : (0:ℝ) < K₁ * (4:ℝ) ^ m * mr ^ 4 :=
    mul_pos (mul_pos hKpos (by positivity)) (pow_pos hmrpos 4)
  have hQT : 2*(d:ℝ)*(1+|a|) + 2*c₀ + 4*mr*(1+mr*R) + 2*(d:ℝ)*Real.log mr + 2*(1+mr*R)
      ≤ Real.exp T' :=
    (sum_le_mul_four_pow_mul_pow_four d m hd hm a hc₀
      (mul_mul_four_pow_add_log_two_le d m hm)).trans
      ((Real.log_le_iff_le_exp hKGMpos).1 (log_mul_four_pow_mul_pow_four_le L m hm hKpos))
  have hCT : (240*((L:ℝ)+1)^3 + K₁ / Real.log 2 + 7) * mr * Real.log (2 * mr) =
      T' + mr * Real.log (2 * mr) := by
    rw [hT']
    ring
  rw [hCT]
  exact (terminal_bound_le_mul d hd a hc₀ hm0 hlogm hRnn hNge hV).trans
    (mul_le_mul_of_nonneg_left (mul_le_exp_exp_of_log_le hNpos hQpos
      (log_two_pow_le_exp L m hm hKpos) hQT (log_two_le_mul_log_two_mul hm1)) (by linarith))

end Decomposition

end MinimalSum

open MinimalSum in
/-- **The splitting recursion.** There is `C > 0`, depending on `k` and `S₀`, such that every
vanishing sum `∑ᵢ bᵢ zᵢ = 0` of `m` `S₀`-units with `h(bᵢ) ≤ V`, `V ≥ 1`, is the sum of finitely
many vanishing rows `β κ` (`∑ κ, β κ = b`) such that on the support of each row every ratio
satisfies `h(zᵢ / zⱼ) ≤ V exp (exp (C m log (2m)))`. -/
theorem exists_terminal_decomposition (hSub : schmidt_subspace_effective)
    (S₀ : Finset (FinitePlace k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z : Fin m → k), (∀ i, IsSUnit S₀ (z i)) →
      ∀ V : ℝ, 1 ≤ V → ∀ b : Fin m → k, ∑ i, b i * z i = 0 → (∀ i, logHeight₁ (b i) ≤ V) →
        ∃ (N : ℕ) (β : Fin N → Fin m → k), (∀ κ, ∑ i, β κ i * z i = 0) ∧ ∑ κ, β κ = b ∧
          ∀ κ i j, β κ i ≠ 0 → β κ j ≠ 0 →
            logHeight₁ (z i / z j) ≤ V * Real.exp (Real.exp (C * m * Real.log (2 * m))) := by
  classical
  obtain ⟨C, hC, hCb⟩ := terminal_bound_le_exp_exp (finrank ℚ k) (Nat.log 2 (finrank ℚ k + 1))
    Module.finrank_pos (Real.log |(discr k : ℝ)|)
    (∑ v ∈ S₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    (Finset.sum_nonneg fun v _ ↦ Real.log_natCast_nonneg _)
  refine ⟨C, hC, fun m z hz V hV b hb hbh ↦ ?_⟩
  obtain ⟨N, β, hβ, hsum, hrat⟩ := exists_terminal_decomposition_aux hSub S₀ z hz m V b
    ((Finset.card_filter_le _ _).trans (by simp)) hb hbh
  refine ⟨N, β, hβ, hsum, fun κ i j hi hj ↦ (hrat κ i j hi hj).trans ?_⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
  convert hCb m hm V hV using 1
  simp only [terminalBound, splitIncrement, lemma22Const]

/-- **The terminal supports of a minimal sum are connected.** If `a` is a minimal vanishing sum and
`a = ∑ κ, α κ` with every row `α κ` vanishing, then the graph joining `i` and `j` when some row
has both entries nonzero is connected (preconnected; `m` may be `0`). -/
theorem preconnected_of_isMinimalVanishingSum {m N : ℕ} {a : Fin m → k}
    (ha : IsMinimalVanishingSum a) (α : Fin N → Fin m → k) (hα : ∀ κ, ∑ i, α κ i = 0)
    (hsum : ∑ κ, α κ = a) :
    (SimpleGraph.fromRel fun i j ↦ ∃ κ, α κ i ≠ 0 ∧ α κ j ≠ 0).Preconnected := by
  obtain ⟨_, _, hmin⟩ := ha
  classical
  set G : SimpleGraph (Fin m) :=
    SimpleGraph.fromRel fun i j ↦ ∃ κ, α κ i ≠ 0 ∧ α κ j ≠ 0 with hG
  by_contra hcon
  rw [SimpleGraph.preconnected_iff_reachable_eq_top] at hcon
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin m, ¬ G.Reachable u v := by
    by_contra h
    push Not at h
    apply hcon
    ext u v
    simpa using h u v
  set s : Finset (Fin m) := Finset.univ.filter (fun i => G.Reachable u i) with hs
  have hmem : ∀ i, i ∈ s ↔ G.Reachable u i := fun i ↦ by simp [hs]
  have hsne : s.Nonempty := ⟨u, (hmem u).2 (SimpleGraph.Reachable.refl (G := G) u)⟩
  have hsproper : s ≠ Finset.univ := by
    intro hcontra
    apply huv
    have : v ∈ s := by rw [hcontra]; exact Finset.mem_univ v
    exact (hmem v).1 this
  have hkey : ∀ κ, (∑ i ∈ s, α κ i) = 0 := by
    intro κ
    by_cases hsub : ∀ i, α κ i ≠ 0 → i ∈ s
    · rw [Finset.sum_subset (Finset.subset_univ s)]
      · exact hα κ
      · intro i _ hi
        by_contra hne
        exact hi (hsub i hne)
    · push Not at hsub
      obtain ⟨i₀, hi₀, hi₀s⟩ := hsub
      rw [Finset.sum_eq_zero]
      intro i hi
      by_contra hne
      have hui : G.Reachable u i := (hmem i).1 hi
      by_cases hij : i = i₀
      · subst hij; exact hi₀s ((hmem i).2 hui)
      · have hedg : G.Adj i i₀ := by
          rw [hG, SimpleGraph.fromRel_adj]
          exact ⟨hij, Or.inl ⟨κ, hne, hi₀⟩⟩
        have hrii₀ : G.Reachable i i₀ :=
          (SimpleGraph.reachable_iff_reflTransGen i i₀).2 (Relation.ReflTransGen.single hedg)
        exact hi₀s ((hmem i₀).2 (hui.trans hrii₀))
  have hfinal : ∑ i ∈ s, a i = 0 := by
    have : ∀ i, a i = ∑ κ, α κ i := by
      intro i
      rw [← hsum]
      simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
    exact Finset.sum_eq_zero (fun κ _ => hkey κ)
  exact hmin s hsne hsproper hfinal

namespace MinimalSum

/-- Heights of ratios add along paths: on a preconnected graph whose edges have ratio height
`≤ B`, every ratio has height `≤ m B`. -/
theorem logHeight₁_div_le_card_mul_of_preconnected {K : Type*} [Field K] [AdmissibleAbsValues K]
    {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Preconnected) (z : Fin m → K) (hz : ∀ i, z i ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hadj : ∀ u w, G.Adj u w → logHeight₁ (z u / z w) ≤ B) (i j : Fin m) :
    logHeight₁ (z i / z j) ≤ m * B := by
  have main : ∀ {u v : Fin m} (p : G.Walk u v), logHeight₁ (z u / z v) ≤ p.length * B := by
    intro u v p
    induction p with
    | nil => simp [div_self (hz _)]
    | @cons a b c hab p ih =>
      have hsplit : z a / z c = (z a / z b) * (z b / z c) := by
        field_simp [hz a, hz b, hz c]
      rw [hsplit, SimpleGraph.Walk.length_cons]
      refine (logHeight₁_mul_le _ _).trans ?_
      have := hadj a b hab
      push_cast
      linarith
  obtain ⟨p, hp⟩ := (hG i j).exists_isPath
  refine (main p).trans ?_
  have hlen : p.length < m := by simpa using hp.length_lt
  gcongr

/-- The factor `m` from the path length is absorbed by raising the constant by `2`. -/
theorem card_mul_le_exp_exp (C₁ : ℝ) (hC₁ : 0 < C₁) (m : ℕ) (hm : 1 ≤ m) (U : ℝ) (hU : 1 ≤ U) :
    m * (U * Real.exp (Real.exp (C₁ * m * Real.log (2 * m)))) ≤
      U * Real.exp (Real.exp ((C₁ + 2) * m * Real.log (2 * m))) := by
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmpos : (0:ℝ) < (m:ℝ) := lt_of_lt_of_le one_pos hm1
  have hlog2m : (0:ℝ) ≤ Real.log (2 * m) := by
    apply Real.log_nonneg
    nlinarith
  set A : ℝ := C₁ * m * Real.log (2 * m) with hA
  set B : ℝ := (C₁ + 2) * m * Real.log (2 * m) with hB
  have hBA : B = A + 2 * m * Real.log (2 * m) := by rw [hA, hB]; ring
  have hA0 : (0:ℝ) ≤ A := by rw [hA]; positivity
  set E : ℝ := Real.exp A with hE
  have hE1 : (1:ℝ) ≤ E := by rw [hE]; exact Real.one_le_exp hA0
  have hEpos : (0:ℝ) < E := lt_of_lt_of_le one_pos hE1
  set T : ℝ := Real.exp (2 * m * Real.log (2 * m)) with hT
  have hlogm : Real.log (m:ℝ) ≤ (m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hmpos]
  have hTge : (m:ℝ) + 1 ≤ T := by
    rw [hT]
    have h2m : (1:ℝ) ≤ 2 * m := by linarith
    have hge : Real.log (2 * m) ≤ 2 * m * Real.log (2 * m) := by nlinarith [hlog2m, h2m]
    have hstep : (2 * m : ℝ) ≤ Real.exp (2 * m * Real.log (2 * m)) := by
      have : Real.exp (Real.log (2 * m)) ≤ Real.exp (2 * m * Real.log (2 * m)) :=
        Real.exp_le_exp.mpr hge
      rwa [Real.exp_log (by positivity)] at this
    linarith
  have hexB : Real.exp B = E * T := by rw [hE, hT, hBA, Real.exp_add]
  have hmain : Real.log (m:ℝ) + E ≤ Real.exp B := by
    rw [hexB]
    have h1 : E * ((m:ℝ) + 1) ≤ E * T := mul_le_mul_of_nonneg_left hTge (le_of_lt hEpos)
    have h2 : E + (m:ℝ) ≤ E * ((m:ℝ) + 1) := by nlinarith [hE1]
    linarith [hlogm]
  have hUpos : (0:ℝ) < U := lt_of_lt_of_le one_pos hU
  have hmexp : (m:ℝ) * Real.exp (Real.exp A) ≤ Real.exp (Real.exp B) := by
    have h := Real.exp_le_exp.mpr hmain
    rwa [Real.exp_add, Real.exp_log hmpos, hE] at h
  calc (m:ℝ) * (U * Real.exp (Real.exp A))
      = U * ((m:ℝ) * Real.exp (Real.exp A)) := by ring
    _ ≤ U * Real.exp (Real.exp B) := mul_le_mul_of_nonneg_left hmexp (le_of_lt hUpos)

end MinimalSum

open MinimalSum in
/-- **Proposition 2.3** (height of a minimal sum). There is `C > 0`, depending only on `k` and
`S₀`, such that if `∑ᵢ cᵢ zᵢ = 0` is minimal, the `zᵢ` are `S₀`-units and `h(cᵢ) ≤ U`, `U ≥ 1`,
then `h(zᵢ / zⱼ) ≤ U exp (exp (C m log (2m)))` for all `i, j`. -/
theorem logHeight₁_div_le_of_isMinimalVanishingSum (hSub : schmidt_subspace_effective)
    (S₀ : Finset (FinitePlace k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (c z : Fin m → k) (U : ℝ), 1 ≤ U → (∀ i, IsSUnit S₀ (z i)) →
      (∀ i, logHeight₁ (c i) ≤ U) → IsMinimalVanishingSum (fun i ↦ c i * z i) →
        ∀ i j, logHeight₁ (z i / z j) ≤ U * Real.exp (Real.exp (C * m * Real.log (2 * m))) := by
  obtain ⟨C₁, hC₁, hdec⟩ := exists_terminal_decomposition hSub S₀
  refine ⟨C₁ + 2, by linarith, fun m c z U hU hz hc hmin i j ↦ ?_⟩
  have hm : 1 ≤ m := Fin.pos i
  obtain ⟨N, β, hβ, hsum, hrat⟩ := hdec m z hz U hU c hmin.2.1 hc
  have hαsum : ∑ κ, (fun i ↦ β κ i * z i) = fun i ↦ c i * z i := by
    funext i
    rw [Finset.sum_apply, ← Finset.sum_mul, ← Finset.sum_apply, hsum]
  have hG := preconnected_of_isMinimalVanishingSum hmin (fun κ i ↦ β κ i * z i) hβ hαsum
  have hB : 0 ≤ U * Real.exp (Real.exp (C₁ * m * Real.log (2 * m))) := by positivity
  refine (logHeight₁_div_le_card_mul_of_preconnected _ hG z (fun i ↦ (hz i).1) _ hB
    (fun u w huw ↦ ?_) i j).trans (card_mul_le_exp_exp C₁ hC₁ m hm U hU)
  rw [SimpleGraph.fromRel_adj] at huw
  rcases huw.2 with ⟨κ, hu, hw⟩ | ⟨κ, hw, hu⟩ <;>
    exact hrat κ u w (left_ne_zero_of_mul hu) (left_ne_zero_of_mul hw)

end BlockCountsUnitEquation
