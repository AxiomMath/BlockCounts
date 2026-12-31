/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.ExternalInputs.SubspaceTheorem
public import BlockCountsUnitEquation.Defs.UnitSum

/-!
# An effective many-term S-unit equation (Report 3, Lemma 2.2)

For `S`-units `x₁, …, x_r` of a number field `k` with `x₁ + ⋯ + x_r = 1`, the explicit Subspace
Theorem, applied with `t = 0` to the `r` coordinate forms and their sum (at each place the
coordinate of largest absolute value replaced by the sum), gives: either `h([x])` is bounded, or
`x` lies on a hyperplane `y ⬝ᵥ x = 0` of small height. The constants are those of
`schmidt_subspace_effective` (Sernau's normalization: heights divided by `d = [k : ℚ]`, exponent
`3 r + 37`), with `n = r`, `R ≤ r + 1` forms, `t = 0` and `η = 0`, not the report's.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height Module

variable {k : Type} [Field k] [NumberField k]

/-- The `r` coordinate forms `x ↦ xᵢ` and their sum `x ↦ x₁ + ⋯ + x_r`, as coefficient rows. -/
noncomputable def coordinateSumForms (k : Type) [Field k] (r : ℕ) : Finset (Fin r → k) :=
  haveI := Classical.decEq (Fin r → k)
  insert 1 ((Finset.univ : Finset (Fin r)).image fun i ↦ Pi.single i 1)

/-- The forms used at a place where the coordinate `j` has the largest absolute value: the
coordinate forms, with the `j`-th one replaced by the sum form. -/
noncomputable def placeForms (k : Type) [Field k] {r : ℕ} (j : Fin r) : Fin r → Fin r → k :=
  fun i ↦ if i = j then 1 else Pi.single i 1

omit [NumberField k] in
/-- Each form in `placeForms k j` belongs to `coordinateSumForms k r`. -/
lemma placeForms_mem {r : ℕ} (j i : Fin r) : placeForms k j i ∈ coordinateSumForms k r := by
  unfold placeForms coordinateSumForms
  split_ifs <;> simp

omit [NumberField k] in
/-- The `m`-th coefficient of the `i`-th form in `placeForms k j`: `1` for the sum form `i = j`,
and the Kronecker delta `δ_{m i}` otherwise. -/
lemma placeForms_apply {r : ℕ} (j i m : Fin r) :
    placeForms k j i m = if i = j then 1 else if m = i then 1 else 0 := by
  unfold placeForms
  split_ifs <;> simp_all

omit [NumberField k] in
/-- The forms `placeForms k j` are linearly independent over `k`. -/
lemma placeForms_linearIndependent {r : ℕ} (j : Fin r) : LinearIndependent k (placeForms k j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hm : ∀ m, g j + (if m = j then 0 else g m) = 0 := by
    intro m
    have := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, placeForms_apply,
      Pi.zero_apply] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl (g := fun i ↦ if m = i then g i else 0) fun i hi ↦ by
        simp [Finset.ne_of_mem_erase hi],
      Finset.sum_ite_eq] at this
    simp only [↓reduceIte, mul_one] at this
    by_cases h : m = j <;> simpa [h] using this
  have hj : g j = 0 := by simpa using hm j
  intro i
  by_cases hi : i = j
  · rw [hi, hj]
  · simpa [hi, hj] using hm i

omit [NumberField k] in
/-- If `∑ xᵢ = 1`, the forms `placeForms k j` evaluate at `x` to `x` with its `j`-th coordinate
replaced by `1`. -/
lemma placeForms_dotProduct {r : ℕ} {x : Fin r → k} (hsum : ∑ i, x i = 1) (j i : Fin r) :
    placeForms k j i ⬝ᵥ x = Function.update x j 1 i := by
  by_cases hi : i = j
  · subst hi
    simp [placeForms, one_dotProduct, hsum]
  · simp [placeForms, hi, single_dotProduct]

omit [NumberField k] in
/-- If `∑ xᵢ = 1`, `f 1 = 1` and `f (x j) = M ≠ 0`, then
`∏ i, f (placeForms k j i ⬝ᵥ x) / M = (∏ i, f (x i)) / M ^ (r + 1)`. -/
lemma prod_placeForms_dotProduct_div {r : ℕ} {f : k → ℝ} (hf1 : f 1 = 1) {x : Fin r → k}
    (hsum : ∑ i, x i = 1) (j : Fin r) {M : ℝ} (hM : f (x j) = M) (hM0 : M ≠ 0) :
    ∏ i, f (placeForms k j i ⬝ᵥ x) / M = (∏ i, f (x i)) / M ^ (r + 1) := by
  simp_rw [placeForms_dotProduct hsum]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  have : ∏ i, f (x i) = M * ∏ i, f (Function.update x j 1 i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i ↦ f (Function.update x j 1 i)) (Finset.mem_univ j)]
    simp only [Function.update_self, hf1, one_mul, hM]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, pow_succ]
  field_simp

/-- The product formula for an `S`-unit `a`, as a finite product over the infinite places and
`S`. -/
lemma IsSUnit.prod_infinitePlace_mul_prod_eq_one {S : Finset (FinitePlace k)} {a : k}
    (ha : IsSUnit S a) : (∏ w : InfinitePlace k, w a ^ w.mult) * ∏ v ∈ S, v a = 1 := by
  rw [← NumberField.prod_abs_eq_one ha.1, finprod_eq_prod_of_mulSupport_subset]
  intro v hv
  by_contra h
  exact hv (ha.2 v h)

/-- The height of a nonzero tuple of `S`-units, as a finite product over the infinite places
and `S`. -/
lemma mulHeight_eq_prod_of_isSUnit {r : ℕ} [Nonempty (Fin r)] (S : Finset (FinitePlace k))
    {x : Fin r → k} (hx : ∀ i, IsSUnit S (x i)) (hxne : x ≠ 0) :
    mulHeight x =
      (∏ w : InfinitePlace k, (⨆ j, w (x j)) ^ w.mult) * ∏ v ∈ S, ⨆ j, v (x j) := by
  rw [NumberField.mulHeight_eq hxne, finprod_eq_prod_of_mulSupport_subset]
  intro v hv
  by_contra h
  refine hv ?_
  simp_rw [(hx _).2 v h]
  exact ciSup_const

/-- With the forms chosen at each place as the coordinate forms with the coordinate of largest
absolute value replaced by the sum, the product in the Subspace Theorem is exactly
`mulHeight x ^ (-(r + 1))`, for `S`-units `xᵢ` summing to `1`. -/
theorem exists_forms_prod_eq_mulHeight_rpow {r : ℕ} (S : Finset (FinitePlace k)) {x : Fin r → k}
    (hx : ∀ i, IsSUnit S (x i)) (hsum : ∑ i, x i = 1) :
    ∃ (L : InfinitePlace k → Fin r → Fin r → k) (M : FinitePlace k → Fin r → Fin r → k),
      (∀ w i, L w i ∈ coordinateSumForms k r) ∧ (∀ v ∈ S, ∀ i, M v i ∈ coordinateSumForms k r) ∧
      (∀ w, LinearIndependent k (L w)) ∧ (∀ v ∈ S, LinearIndependent k (M v)) ∧
      (∏ w : InfinitePlace k, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
          ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) =
        mulHeight x ^ (-((r : ℝ) + 1)) := by
  classical
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hsum
  have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i ↦ (hx i).1
  have hxne : x ≠ 0 := by
    rintro rfl
    simp at hsum
  choose jw hjw using fun w : InfinitePlace k ↦ exists_eq_ciSup_of_finite (f := fun j ↦ w (x j))
  choose jv hjv using fun v : FinitePlace k ↦ exists_eq_ciSup_of_finite (f := fun j ↦ v (x j))
  refine ⟨fun w ↦ placeForms k (jw w), fun v ↦ placeForms k (jv v), fun w i ↦ placeForms_mem _ _,
    fun v _ i ↦ placeForms_mem _ _, fun w ↦ placeForms_linearIndependent _,
    fun v _ ↦ placeForms_linearIndependent _, ?_⟩
  have hMw0 : ∀ w : InfinitePlace k, (⨆ j, w (x j)) ≠ 0 := fun w ↦ by
    rw [← hjw w]
    exact (InfinitePlace.pos_iff.2 (hx0 _)).ne'
  have hMv0 : ∀ v : FinitePlace k, (⨆ j, v (x j)) ≠ 0 := fun v ↦ by
    rw [← hjv v]
    exact (FinitePlace.pos_iff.2 (hx0 _)).ne'
  have hw : ∀ w : InfinitePlace k,
      (∏ i, (w (placeForms k (jw w) i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) =
        ((∏ i, w (x i)) / (⨆ j, w (x j)) ^ (r + 1)) ^ w.mult := fun w ↦ by
    rw [Finset.prod_pow, prod_placeForms_dotProduct_div (by simp) hsum (jw w) (hjw w) (hMw0 w)]
  have hv : ∀ v : FinitePlace k,
      ∏ i, v (placeForms k (jv v) i ⬝ᵥ x) / (⨆ j, v (x j)) =
        (∏ i, v (x i)) / (⨆ j, v (x j)) ^ (r + 1) := fun v ↦
    prod_placeForms_dotProduct_div (by simp) hsum (jv v) (hjv v) (hMv0 v)
  simp only [hw, hv]
  have hnum : (∏ w : InfinitePlace k, (∏ i, w (x i)) ^ w.mult) * ∏ v ∈ S, ∏ i, v (x i) = 1 := by
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm, Finset.prod_comm (s := S), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ (hx i).prod_infinitePlace_mul_prod_eq_one
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm, hnum]
  have hden : (∏ w : InfinitePlace k, ((⨆ j, w (x j)) ^ (r + 1)) ^ w.mult) *
      ∏ v ∈ S, (⨆ j, v (x j)) ^ (r + 1) = mulHeight x ^ (r + 1) := by
    rw [mulHeight_eq_prod_of_isSUnit S hx hxne, mul_pow, Finset.prod_pow]
    congr 1
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hden, Real.rpow_neg (mulHeight_pos x).le, one_div]
  congr 1
  exact_mod_cast (Real.rpow_natCast _ (r + 1)).symm

omit [NumberField k] in
/-- If `f 0 = 0` and `f 1 = 1`, and every `c i` is `0` or `1` with some `c i₀ = 1`, then
`⨆ i, f (c i) = 1`. -/
lemma iSup_eq_one_of_forall_eq_zero_or_eq_one {ι : Type*} [Finite ι] {f : k → ℝ} (h0 : f 0 = 0)
    (h1 : f 1 = 1) {c : ι → k} (hc : ∀ i, c i = 0 ∨ c i = 1) {i₀ : ι} (hi₀ : c i₀ = 1) :
    ⨆ i, f (c i) = 1 := by
  have : Nonempty ι := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i ↦ by rcases hc i with h | h <;> simp [h, h0, h1]
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by simp [hi₀, h1])

/-- A tuple with all entries `0` or `1`, not all `0`, has height one. -/
lemma mulHeight_eq_one_of_forall_eq_zero_or_eq_one {ι : Type*} [Finite ι] {c : ι → k}
    (hc : ∀ i, c i = 0 ∨ c i = 1) {i₀ : ι} (hi₀ : c i₀ = 1) : mulHeight c = 1 := by
  have hcne : c ≠ 0 := fun h ↦ by simp [h] at hi₀
  have hw : ∀ w : InfinitePlace k, ⨆ i, w (c i) = 1 := fun w ↦
    iSup_eq_one_of_forall_eq_zero_or_eq_one (map_zero w) (map_one w) hc hi₀
  have hv : ∀ v : FinitePlace k, ⨆ i, v (c i) = 1 := fun v ↦
    iSup_eq_one_of_forall_eq_zero_or_eq_one (map_zero v) (map_one v) hc hi₀
  rw [NumberField.mulHeight_eq hcne]
  simp [hw, hv]

/-- The forms in `coordinateSumForms` have height zero. -/
lemma logHeight_cons_one_eq_zero {r : ℕ} {l : Fin r → k} (hl : l ∈ coordinateSumForms k r) :
    logHeight (Fin.cons 1 l : Fin (r + 1) → k) = 0 := by
  have hl' : ∀ j, l j = 0 ∨ l j = 1 := by
    unfold coordinateSumForms at hl
    rcases (@Finset.mem_insert _ (Classical.decEq _) _ _ _).1 hl with rfl | hl
    · simp
    · obtain ⟨i, -, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).1 hl
      intro j
      by_cases h : j = i <;> simp [h]
  rw [logHeight_eq_log_mulHeight, mulHeight_eq_one_of_forall_eq_zero_or_eq_one (i₀ := 0)
    (fun j ↦ Fin.cases (by simp) (fun j ↦ by simpa using hl' j) j) (by simp), Real.log_one]

omit [NumberField k] in
/-- The set `coordinateSumForms k r` has at most `r + 1` elements. -/
lemma card_coordinateSumForms_le (r : ℕ) : (coordinateSumForms k r).card ≤ r + 1 := by
  unfold coordinateSumForms
  refine (@Finset.card_insert_le _ (Classical.decEq _) _ _).trans ?_
  let := Classical.decEq (Fin r → k)
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r)))
    (f := fun i ↦ (Pi.single i 1 : Fin r → k))

/-- **Lemma 2.2** (Sernau's normalization). If `x₁, …, x_r` are `S`-units with `∑ xᵢ = 1`, then
either `h([x]) = logHeight x / d` is less than
`2 ^ ((16 (2r + 2)) ^ (3r + 37) (⌊log₂ (d + 1)⌋ + 1) ^ 3)` times
`1 + log |Δ_k| + ∑_{v ∈ S} log N(v) / d`, or some nonzero row `y` over `k` with `y ⬝ᵥ x = 0` has
`logHeight y / d ≤ 4 ^ r (r + 1) ^ 2`. -/
theorem logHeight_lt_or_exists_hyperplane (hSub : schmidt_subspace_effective) {r : ℕ}
    (S : Finset (FinitePlace k)) {x : Fin r → k} (hx : ∀ i, IsSUnit S (x i))
    (hsum : ∑ i, x i = 1) :
    logHeight x / finrank ℚ k <
        2 ^ ((16 * (2 * r + 2)) ^ (3 * r + 37) * (Nat.log 2 (finrank ℚ k + 1) + 1) ^ 3) *
          (1 + Real.log |(discr k : ℝ)| +
            (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ k) ∨
      ∃ y : Fin r → k, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / finrank ℚ k ≤ 4 ^ r * (r + 1) ^ 2 := by
  classical
  set d := finrank ℚ k with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set B := 1 + Real.log |(discr k : ℝ)| +
    (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d with hB
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ Real.log |(discr k : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))
    have h2 : 0 ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d :=
      div_nonneg (Finset.sum_nonneg fun v _ ↦ Real.log_natCast_nonneg _) hd0.le
    linarith
  by_cases hlt : logHeight x / d < 2 ^ ((16 * (2 * r + 2)) ^ (3 * r + 37) *
      (Nat.log 2 (d + 1) + 1) ^ 3) * B
  · exact Or.inl hlt
  right
  push Not at hlt
  have hxne : x ≠ 0 := by
    rintro rfl
    simp at hsum
  obtain ⟨L, M, hL, hM, hLi, hMi, hprod⟩ := exists_forms_prod_eq_mulHeight_rpow S hx hsum
  have hR := card_coordinateSumForms_le (k := k) r
  have key := hSub (K := k) (d := d) (n := r) rfl (coordinateSumForms k r) rfl (η := 0)
    (fun l hl ↦ by rw [logHeight_cons_one_eq_zero hl, zero_div]) S L M hL hM hLi hMi 0 hxne
    le_rfl (le_of_eq (by rw [hprod]; norm_num)) ?_
  · simpa using key
  · rw [add_zero, ← logHeight_eq_log_mulHeight]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hB0) hlt
    refine pow_le_pow_right₀ (by norm_num) ?_
    simp only [zero_add, one_pow, mul_one]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

/-- Multiplying an `S`-unit by a nonzero `c` gives an `S'`-unit once `S'` contains `S` and the
places where `|c|_v ≠ 1`. -/
lemma isSUnit_mul_of_subset {S S' : Finset (FinitePlace k)} {c a : k} (hc : c ≠ 0)
    (ha : IsSUnit S a) (hS : S ⊆ S') (hcS : ∀ v : FinitePlace k, v c ≠ 1 → v ∈ S') :
    IsSUnit S' (c * a) := by
  refine ⟨mul_ne_zero hc ha.1, fun v hv ↦ ?_⟩
  rw [map_mul, ha.2 v fun h ↦ hv (hS h), mul_one]
  by_contra h
  exact hv (hcS v h)

/-- If a nonzero row `y` is orthogonal to `![a, b]` with `b ≠ 0`, then `h₁(a / b)` is the height
of `y`. -/
lemma logHeight₁_div_eq_logHeight_of_dotProduct_eq_zero {a b : k} (hb : b ≠ 0) {y : Fin 2 → k}
    (hy0 : y ≠ 0) (hyx : y ⬝ᵥ ![a, b] = 0) : logHeight₁ (a / b) = logHeight y := by
  have hyx' : y 0 * a + y 1 * b = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hyx
  have hy00 : y 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hyx'
    have h1' : y 1 = 0 := (mul_eq_zero.1 hyx').resolve_right hb
    exact hy0 (funext fun i ↦ by fin_cases i <;> simp [h0, h1'])
  have hq : a / b = -(y 1 / y 0) := by
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hb hy00, div_eq_zero_iff]
    exact Or.inl (by linear_combination hyx')
  have hyy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hq, logHeight₁_neg, logHeight₁_div_eq_logHeight, logHeight_swap, ← hyy]

/-- On solutions of `α x + β y = 1` with `y ≠ 0`, the ratio `α x / (β y)` determines `(x, y)`. -/
lemma injOn_div_of_add_eq_one {α β : k} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Set.InjOn (fun p : k × k ↦ α * p.1 / (β * p.2)) {p | p.2 ≠ 0 ∧ α * p.1 + β * p.2 = 1} := by
  have key : ∀ r : k × k, r.2 ≠ 0 → α * r.1 + β * r.2 = 1 →
      β * r.2 * (α * r.1 / (β * r.2) + 1) = 1 := by
    intro r hr h
    field_simp
    linear_combination h
  rintro p ⟨hp2, hp⟩ q ⟨hq2, hq⟩ (hpq : α * p.1 / (β * p.2) = α * q.1 / (β * q.2))
  have h1 := key p hp2 hp
  have h2 := key q hq2 hq
  rw [hpq] at h1
  have hne : α * q.1 / (β * q.2) + 1 ≠ 0 := fun h ↦ by simp [h] at h2
  have e2 : β * p.2 = β * q.2 := mul_right_cancel₀ hne (h1.trans h2.symm)
  have e1 : α * p.1 = α * q.1 := by linear_combination hp - hq - e2
  exact Prod.ext (mul_left_cancel₀ hα e1) (mul_left_cancel₀ hβ e2)

/-- **The two-term unit equation.** For nonzero `α, β`, the equation `α x + β y = 1` has only
finitely many solutions in `S`-units `x, y` of `k`. -/
theorem finite_setOf_two_term_unit_equation (hSub : schmidt_subspace_effective)
    (S : Finset (FinitePlace k)) {α β : k} (hα : α ≠ 0) (hβ : β ≠ 0) :
    {p : k × k | IsSUnit S p.1 ∧ IsSUnit S p.2 ∧ α * p.1 + β * p.2 = 1}.Finite := by
  classical
  set d := finrank ℚ k
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set Tα := (FinitePlace.hasFiniteMulSupport hα).toFinset
  set Tβ := (FinitePlace.hasFiniteMulSupport hβ).toFinset
  set S' := S ∪ Tα ∪ Tβ
  have hαS : ∀ v : FinitePlace k, v α ≠ 1 → v ∈ S' := fun v hv ↦ by
    simp only [S', Finset.mem_union]
    exact Or.inl (Or.inr ((Set.Finite.mem_toFinset _).2 hv))
  have hβS : ∀ v : FinitePlace k, v β ≠ 1 → v ∈ S' := fun v hv ↦ by
    simp only [S', Finset.mem_union]
    exact Or.inr ((Set.Finite.mem_toFinset _).2 hv)
  have hSS : S ⊆ S' := fun v hv ↦ by simp [S', hv]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ {x : Fin 2 → k}, (∀ i, IsSUnit S' (x i)) → ∑ i, x i = 1 →
      logHeight x / d < A ∨ ∃ y : Fin 2 → k, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ A :=
    ⟨max _ _, fun hx hs ↦ (logHeight_lt_or_exists_hyperplane hSub S' hx hs).imp
      (fun h ↦ h.trans_le (le_max_left _ _))
      (fun ⟨y, h1, h2, h3⟩ ↦ ⟨y, h1, h2, h3.trans (le_max_right _ _)⟩)⟩
  refine Set.Finite.of_finite_image ?_ <| (injOn_div_of_add_eq_one hα hβ).mono
    fun p (hp : IsSUnit S p.1 ∧ IsSUnit S p.2 ∧ α * p.1 + β * p.2 = 1) ↦
      show p.2 ≠ 0 ∧ α * p.1 + β * p.2 = 1 from ⟨hp.2.1.1, hp.2.2⟩
  refine (NumberField.finite_setOfPred_logHeight₁_le k (A * d)).subset ?_
  rintro _ ⟨p, ⟨h1, h2, h⟩, rfl⟩
  set x : Fin 2 → k := ![α * p.1, β * p.2]
  have hx : ∀ i, IsSUnit S' (x i) := by
    intro i
    fin_cases i
    · exact isSUnit_mul_of_subset hα h1 hSS hαS
    · exact isSUnit_mul_of_subset hβ h2 hSS hβS
  have hsum : ∑ i, x i = 1 := by simpa [x, Fin.sum_univ_two] using h
  have hx1 : β * p.2 ≠ 0 := mul_ne_zero hβ h2.1
  change logHeight₁ (α * p.1 / (β * p.2)) ≤ A * d
  rcases hA hx hsum with hlt | ⟨y, hy0, hyx, hy⟩
  · rw [logHeight₁_div_eq_logHeight]
    exact ((div_lt_iff₀ hd0).1 hlt).le
  · rw [logHeight₁_div_eq_logHeight_of_dotProduct_eq_zero hx1 hy0 hyx]
    exact (div_le_iff₀ hd0).1 hy

end BlockCountsUnitEquation
