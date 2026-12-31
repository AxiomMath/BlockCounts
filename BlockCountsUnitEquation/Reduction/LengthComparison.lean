/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib

/-!
# Comparing word lengths through the convex hull (Report 3, Proposition 3.2, "Comparing lengths")

If the lattice vectors `v_s` (the coordinates `[N(s)]` of the letter norms) admit no nontrivial
vanishing combination with nonnegative integer coefficients, then `0` is not in their convex hull
(a rational convex combination would clear to such a combination), so some linear functional is
positive on all of them, and the `ℓ¹` norm of `∑ n_s v_s` is at least a fixed multiple of `∑ n_s`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

namespace LengthComparison


/-! ### Linear independence over ℚ implies over ℝ -/

private theorem lin_ind_R {ι : Type*} [Fintype ι] {b : ℕ} (u : ι → Fin b → ℚ)
    (hu : LinearIndependent ℚ u) :
    LinearIndependent ℝ (fun s i => ((u s i : ℚ) : ℝ)) := by
  have hti : LinearIndependent ℝ (fun s => (1 : ℝ) ⊗ₜ[ℚ] u s) :=
    Module.Flat.linearIndependent_one_tmul hu
  let e := Algebra.TensorProduct.piScalarRight ℚ ℝ ℝ (Fin b)
  have hmap : LinearIndependent ℝ (e.toLinearMap ∘ (fun s => (1 : ℝ) ⊗ₜ[ℚ] u s)) :=
    hti.map' e.toLinearMap (e.toLinearMap.ker_eq_bot.mpr e.injective)
  have heq : (e.toLinearMap ∘ (fun s => (1 : ℝ) ⊗ₜ[ℚ] u s)) = (fun s i => ((u s i : ℚ) : ℝ)) := by
    funext s i
    change e ((1 : ℝ) ⊗ₜ[ℚ] u s) i = ((u s i : ℚ) : ℝ)
    rw [Algebra.TensorProduct.piScalarRight_tmul]
    simp
  rwa [heq] at hmap

private noncomputable def castLin (b : ℕ) : (Fin b → ℚ) →ₗ[ℚ] (Fin b → ℝ) :=
  { toFun := fun f i => (f i : ℝ)
    map_add' x y := by
      funext i
      simp
    map_smul' c x := by
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Rat.smul_def]
      push_cast
      rw [id_eq, mul_comm] }

/-! ### Rank over ℚ equals rank over ℝ -/

private theorem rank_eq {ι : Type*} [Fintype ι] {b : ℕ} (u : ι → Fin b → ℚ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range u))
      = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun s i => ((u s i : ℚ) : ℝ)))) := by
  set w : ι → (Fin b → ℝ) := fun s i => ((u s i : ℚ) : ℝ) with hw
  obtain ⟨c, hcb, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range u)
  have hcfin : c.Finite := (Set.finite_range u).subset hcb
  let : Fintype c := hcfin.fintype
  have hQ : Module.finrank ℚ (Submodule.span ℚ (Set.range u)) = Fintype.card c := by
    rw [← hspan]
    have := finrank_span_eq_card hli
    rwa [Subtype.range_coe] at this
  have hliR : LinearIndependent ℝ (fun x : c => (fun i => (((x : Fin b → ℚ) i : ℚ) : ℝ))) :=
    lin_ind_R (fun x : c => (x : Fin b → ℚ)) hli
  have hrange_eq : Set.range (fun x : c => (castLin b) (x : Fin b → ℚ)) = (castLin b) '' c := by
    ext y
    simp [Set.mem_image, Subtype.exists]
  have hspanR : Submodule.span ℝ (Set.range (fun x : c => (castLin b) (x : Fin b → ℚ)))
      = Submodule.span ℝ (Set.range w) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      obtain ⟨s, hs⟩ := hcb x.2
      refine Set.mem_range.mpr ⟨s, funext fun i => ?_⟩
      change (↑(u s i) : ℝ) = ↑((x : Fin b → ℚ) i)
      rw [hs]
    · rw [hrange_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      have hus : u s ∈ Submodule.span ℚ c := hspan ▸ Submodule.subset_span ⟨s, rfl⟩
      have hcast_mem : (castLin b) (u s) ∈ Submodule.span ℚ ((castLin b) '' c) := by
        rw [← LinearMap.map_span]
        exact Submodule.mem_map_of_mem hus
      have h2 : (castLin b) (u s) ∈ (Submodule.span ℝ ((castLin b) '' c)).restrictScalars ℚ :=
        Submodule.span_le_restrictScalars ℚ ℝ _ hcast_mem
      exact h2
  have hR : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = Fintype.card c := by
    have hliR' : LinearIndependent ℝ (fun x : c => (castLin b) (x : Fin b → ℚ)) := by
      convert hliR using 2 with x i
      rfl
    rw [← hspanR]
    exact finrank_span_eq_card hliR'
  rw [hQ, hR]

/-! ### Minimal support forces the kernel to be spanned -/

private theorem false_of_zero_on_support {ι : Type*} [Fintype ι] {b : ℕ} (w : ι → Fin b → ℝ)
    (T : Finset ι)
    (hmin : ∀ y : ι → ℝ, (∀ s, 0 ≤ y s) → y ≠ 0 → (∑ s, y s • w s = 0) →
      T.card ≤ (Finset.univ.filter (fun s => y s ≠ 0)).card)
    (z : ι → ℝ) (hz0 : ∀ s, 0 ≤ z s) (hzne : z ≠ 0) (hzker : ∑ s, z s • w s = 0)
    (hzT : ∀ s ∉ T, z s = 0) {s₀ : ι} (hs₀T : s₀ ∈ T) (hs₀z : z s₀ = 0) : False := by
  have hssub : Finset.univ.filter (fun s => z s ≠ 0) ⊂ T := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, fun heq => ?_⟩
    · intro s hs
      simp only [Finset.mem_filter] at hs
      by_contra hsT
      exact hs.2 (hzT s hsT)
    · have : s₀ ∈ Finset.univ.filter (fun s => z s ≠ 0) := heq ▸ hs₀T
      exact (Finset.mem_filter.mp this).2 hs₀z
  exact absurd (hmin z hz0 hzne hzker) (not_le.mpr (Finset.card_lt_card hssub))

private theorem exists_eq_smul_of_exists_pos {ι : Type*} [Fintype ι] {b : ℕ}
    (w : ι → Fin b → ℝ) (T : Finset ι) (x₀ : ι → ℝ)
    (hx₀pos : ∀ s ∈ T, 0 < x₀ s) (hx₀out : ∀ s ∉ T, x₀ s = 0) (hx₀ker : ∑ s, x₀ s • w s = 0)
    (hmin : ∀ y : ι → ℝ, (∀ s, 0 ≤ y s) → y ≠ 0 → (∑ s, y s • w s = 0) →
      T.card ≤ (Finset.univ.filter (fun s => y s ≠ 0)).card)
    (y : ι → ℝ) (hyT : ∀ s ∉ T, y s = 0) (hyker : ∑ s, y s • w s = 0)
    (hpos : ∃ s ∈ T, 0 < y s) : ∃ c : ℝ, y = c • x₀ := by
  by_contra hcon
  push Not at hcon
  set S : Finset ι := T.filter (fun s => 0 < y s) with hS
  have hSne : S.Nonempty := by
    obtain ⟨s, hsT, hs⟩ := hpos
    exact ⟨s, by simp [hS, hsT, hs]⟩
  obtain ⟨sstar, hsstarmem, hsstamin⟩ := S.exists_min_image (fun s => x₀ s / y s) hSne
  have hsstarT : sstar ∈ T := (Finset.mem_filter.mp hsstarmem).1
  have hsstarpos : 0 < y sstar := (Finset.mem_filter.mp hsstarmem).2
  set lam := x₀ sstar / y sstar with hlam
  have hlampos : 0 < lam := div_pos (hx₀pos sstar hsstarT) hsstarpos
  refine false_of_zero_on_support w T hmin (fun s => x₀ s - lam * y s) ?_ ?_ ?_ ?_ hsstarT ?_
  · intro s
    by_cases hsT : s ∈ T
    · by_cases hys : 0 < y s
      · have hle : lam ≤ x₀ s / y s := hsstamin s (Finset.mem_filter.mpr ⟨hsT, hys⟩)
        rw [le_div_iff₀ hys] at hle
        nlinarith [hle]
      · push Not at hys
        have hx := hx₀pos s hsT
        nlinarith [mul_nonneg hlampos.le (neg_nonneg.mpr hys)]
    · simp [hx₀out s hsT, hyT s hsT]
  · intro hz
    apply hcon (1 / lam)
    funext s
    have hzs : x₀ s - lam * y s = 0 := by simpa using congrFun hz s
    have hlamne : lam ≠ 0 := hlampos.ne'
    rw [Pi.smul_apply]
    simp only [smul_eq_mul]
    field_simp
    nlinarith [hzs]
  · simp only [sub_smul]
    rw [Finset.sum_sub_distrib, hx₀ker]
    have : ∑ s, (lam * y s) • w s = lam • ∑ s, y s • w s := by
      simp_rw [Finset.smul_sum, smul_smul]
    rw [this, hyker, smul_zero, sub_zero]
  · intro s hsT
    simp [hx₀out s hsT, hyT s hsT]
  · rw [hlam]
    have : y sstar ≠ 0 := hsstarpos.ne'
    field_simp
    ring

private theorem reduce {ι : Type*} [Fintype ι] {b : ℕ} (w : ι → Fin b → ℝ)
    (T : Finset ι) (x₀ : ι → ℝ)
    (hx₀pos : ∀ s ∈ T, 0 < x₀ s)
    (hx₀out : ∀ s ∉ T, x₀ s = 0)
    (hx₀ker : ∑ s, x₀ s • w s = 0)
    (hmin : ∀ y : ι → ℝ, (∀ s, 0 ≤ y s) → y ≠ 0 → (∑ s, y s • w s = 0) →
      T.card ≤ (Finset.univ.filter (fun s => y s ≠ 0)).card) :
    ∀ y : ι → ℝ, (∀ s ∉ T, y s = 0) → (∑ s, y s • w s = 0) → ∃ c : ℝ, y = c • x₀ := by
  intro y hyT hyker
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  by_cases hpos : ∃ s ∈ T, 0 < y s
  · exact exists_eq_smul_of_exists_pos w T x₀ hx₀pos hx₀out hx₀ker hmin y hyT hyker hpos
  push Not at hpos
  have hneg : ∃ s ∈ T, 0 < (-y) s := by
    by_contra h
    push Not at h
    apply hy0
    funext s
    by_cases hsT : s ∈ T
    · exact le_antisymm (hpos s hsT) (by simpa using h s hsT)
    · exact hyT s hsT
  obtain ⟨c, hc⟩ := exists_eq_smul_of_exists_pos w T x₀ hx₀pos hx₀out hx₀ker hmin (-y)
    (fun s hs => by simp [hyT s hs])
    (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hyker, neg_zero]) hneg
  exact ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩

/-! ### Helpers -/

private noncomputable def comboMap {T : Type*} [Fintype T] {b : ℕ} {k : Type*} [Field k]
    (cols : T → Fin b → k) : (T → k) →ₗ[k] (Fin b → k) :=
  { toFun := fun y => ∑ s, y s • cols s
    map_add' := by intro a b; simp [Finset.sum_add_distrib, add_smul]
    map_smul' := by intro c a; simp [Finset.smul_sum, smul_smul] }

private theorem range_sum_map {T : Type*} [Fintype T] {b : ℕ} {k : Type*} [Field k]
    (cols : T → Fin b → k) :
    LinearMap.range (comboMap cols) = Submodule.span k (Set.range cols) := by
  classical
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change (∑ s, y s • cols s) ∈ Submodule.span k (Set.range cols)
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (Set.mem_range_self s))
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change cols s ∈ LinearMap.range (comboMap cols)
    rw [LinearMap.mem_range]
    refine ⟨Pi.single s 1, ?_⟩
    simp [comboMap]

private theorem sum_coe_eq {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M] [DecidableEq ι]
    (T : Finset ι) (g : ι → M) (hg : ∀ s ∉ T, g s = 0) :
    (∑ s : ↥T, g s.val) = ∑ s, g s := by
  rw [Finset.sum_coe_sort T g]
  exact Finset.sum_subset (Finset.subset_univ T) (fun s _ hs => hg s hs)

/-! ### Kernels over ℚ and over ℝ -/

private theorem finrank_ker_comboMap_rat_eq_real {T : Type*} [Fintype T] {b : ℕ}
    (v : T → Fin b → ℤ) :
    Module.finrank ℚ (LinearMap.ker (comboMap fun s i => (v s i : ℚ)))
      = Module.finrank ℝ (LinearMap.ker (comboMap fun s i => (v s i : ℝ))) := by
  have hQ := LinearMap.finrank_range_add_finrank_ker (comboMap fun s i => (v s i : ℚ))
  have hR := LinearMap.finrank_range_add_finrank_ker (comboMap fun s i => (v s i : ℝ))
  have hcast : (fun s i => (v s i : ℝ)) = fun s i => (((v s i : ℚ)) : ℝ) := by
    funext s i
    simp
  have hrank : Module.finrank ℚ (LinearMap.range (comboMap fun s i => (v s i : ℚ)))
      = Module.finrank ℝ (LinearMap.range (comboMap fun s i => (v s i : ℝ))) := by
    rw [range_sum_map, range_sum_map, hcast]
    exact rank_eq _
  rw [hrank, Module.finrank_pi] at hQ
  rw [Module.finrank_pi] at hR
  omega

private theorem ker_comboMap_eq_span_singleton {ι : Type*} [Fintype ι] {b : ℕ}
    (w : ι → Fin b → ℝ) (T : Finset ι) (x₀ : ι → ℝ) (hx₀out : ∀ s ∉ T, x₀ s = 0)
    (hx₀ker : ∑ s, x₀ s • w s = 0)
    (hreduce : ∀ y : ι → ℝ, (∀ s ∉ T, y s = 0) → (∑ s, y s • w s = 0) → ∃ c : ℝ, y = c • x₀) :
    LinearMap.ker (comboMap fun s : T => w s) = Submodule.span ℝ {fun s : T => x₀ s} := by
  classical
  apply le_antisymm
  · intro y hyker
    set yext : ι → ℝ := fun s => if h : s ∈ T then y ⟨s, h⟩ else 0 with hyext
    have hyextT : ∀ s ∉ T, yext s = 0 := by intro s hs; simp [hyext, hs]
    have hyextker : ∑ s, yext s • w s = 0 := by
      apply LinearMap.mem_ker.mp at hyker
      simp only [comboMap] at hyker
      have heq : (∑ s : ↥T, y s • w s.val) = ∑ s, yext s • w s := by
        rw [← sum_coe_eq T (fun i => yext i • w i) fun s hs => by simp [hyextT s hs]]
        apply Finset.sum_congr rfl
        intro s _
        simp [hyext]
      rw [← heq]
      exact hyker
    obtain ⟨c, hc⟩ := hreduce yext hyextT hyextker
    refine Submodule.mem_span_singleton.mpr ⟨c, funext fun s => ?_⟩
    have hcs := congrFun hc s.val
    simp only [hyext, s.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hcs
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hcs.symm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change ∑ s : T, x₀ s • w s = 0
    rw [← hx₀ker, sum_coe_eq T (fun i => x₀ i • w i) fun s hs => by simp [hx₀out s hs]]

private theorem finrank_ker_comboMap_eq_one {ι : Type*} [Fintype ι] {b : ℕ}
    (w : ι → Fin b → ℝ) (T : Finset ι) (x₀ : ι → ℝ) (hx₀T : (fun s : T => x₀ s) ≠ 0)
    (hx₀out : ∀ s ∉ T, x₀ s = 0) (hx₀ker : ∑ s, x₀ s • w s = 0)
    (hreduce : ∀ y : ι → ℝ, (∀ s ∉ T, y s = 0) → (∑ s, y s • w s = 0) → ∃ c : ℝ, y = c • x₀) :
    Module.finrank ℝ (LinearMap.ker (comboMap fun s : T => w s)) = 1 := by
  rw [ker_comboMap_eq_span_singleton w T x₀ hx₀out hx₀ker hreduce, finrank_span_singleton hx₀T]

private theorem exists_rat_ker_of_finrank_pos {ι : Type*} [Fintype ι] {b : ℕ}
    (v : ι → Fin b → ℤ) (T : Finset ι)
    (hT : 0 < Module.finrank ℚ (LinearMap.ker (comboMap fun (s : T) i => (v s i : ℚ)))) :
    ∃ q : ι → ℚ, q ≠ 0 ∧ (∀ s ∉ T, q s = 0) ∧ ∑ s, q s • (fun i => (v s i : ℚ)) = 0 := by
  classical
  have := Module.nontrivial_of_finrank_pos hT
  obtain ⟨qT, hqT⟩ := exists_ne (0 : LinearMap.ker (comboMap fun (s : T) i => (v s i : ℚ)))
  have hqTmem := LinearMap.mem_ker.mp qT.2
  simp only [comboMap] at hqTmem
  set q : ι → ℚ := fun s => if h : s ∈ T then (qT : T → ℚ) ⟨s, h⟩ else 0 with hq
  have hqT0 : ∀ s ∉ T, q s = 0 := by intro s hs; simp [hq, hs]
  refine ⟨q, fun h => hqT (Subtype.ext (funext fun s => ?_)), hqT0, ?_⟩
  · simpa [hq] using congrFun h s.val
  · rw [← sum_coe_eq T (fun s => q s • fun i => (v s i : ℚ)) fun s hs => by simp [hqT0 s hs]]
    simpa [hq] using hqTmem

/-- A finite family of rationals has a common denominator `D > 0`: every `q s * D` is an
integer. -/
theorem exists_nat_mul_eq_int {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ s, ∃ k : ℤ, q s * D = k := by
  have := Fintype.ofFinite ι
  refine ⟨∏ s, (q s).den, Finset.prod_pos fun s _ => (q s).pos, fun s => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun t => (q t).den) (Finset.mem_univ s)
  refine ⟨(q s).num * m, ?_⟩
  rw [hm]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem clear_den {ι : Type*} [Fintype ι] {b : ℕ} (v : ι → Fin b → ℤ)
    (q : ι → ℚ) (hq0 : ∀ s, 0 ≤ q s) (hker : ∑ s, q s • (fun i => (v s i : ℚ)) = 0)
    (hne : q ≠ 0) : ∃ n : ι → ℕ, n ≠ 0 ∧ ∑ s, (n s : ℤ) • v s = 0 := by
  obtain ⟨Dn, hDnpos, hint⟩ := exists_nat_mul_eq_int q
  set D : ℚ := (Dn : ℚ) with hD
  have hDpos : 0 < D := by
    rw [hD]
    exact_mod_cast hDnpos
  have hnum0 : ∀ s, 0 ≤ (q s * D).num := fun s =>
    Rat.num_nonneg.mpr (mul_nonneg (hq0 s) hDpos.le)
  refine ⟨fun s => ((q s * D).num).toNat, fun hn => hne (funext fun s => ?_), ?_⟩
  · have hns : ((q s * D).num).toNat = 0 := congrFun hn s
    have : (q s * D).num = 0 := by have := hnum0 s; omega
    exact (mul_eq_zero.mp (Rat.num_eq_zero.mp this)).resolve_right hDpos.ne'
  · have hcast : ∀ s, (((((q s * D).num).toNat : ℕ)) : ℚ) = q s * D := by
      intro s
      obtain ⟨k, hk⟩ := hint s
      have hnum : (q s * D).num = k := by
        rw [hk]
        exact Rat.num_intCast k
      have h1 : ((((q s * D).num).toNat : ℕ) : ℤ) = (q s * D).num := by
        have := hnum0 s
        omega
      have : (((q s * D).num).toNat : ℚ) = (((((q s * D).num).toNat : ℕ) : ℤ) : ℚ) :=
        (Int.cast_natCast _).symm
      rw [this, h1, hnum, hk]
    have hsumQ : ∑ s, ((((q s * D).num).toNat : ℕ) : ℚ) • (fun i => (v s i : ℚ)) = 0 := by
      have hstep1 : ∑ s, ((((q s * D).num).toNat : ℕ) : ℚ) • (fun i => (v s i : ℚ))
          = ∑ s, (q s * D) • (fun i => (v s i : ℚ)) :=
        Finset.sum_congr rfl fun s _ => by rw [hcast s]
      have hstep2 : ∑ s, (q s * D) • (fun i => (v s i : ℚ))
          = D • ∑ s, q s • (fun i => (v s i : ℚ)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_smul, mul_comm D (q s)]
      rw [hstep1, hstep2, hker, smul_zero]
    apply_fun (fun (z : Fin b → ℚ) (i : Fin b) => z i) at hsumQ
    have hz : ∑ s, (((q s * D).num).toNat : ℤ) • v s = 0 := by
      funext i
      have hcast := congrFun hsumQ i
      simp only [Finset.sum_apply, Pi.zero_apply] at hcast
      have h2 : ((((∑ s, (((q s * D).num).toNat : ℤ) • v s) i : ℤ)) : ℚ) = 0 := by
        rw [← hcast, Finset.sum_apply, Int.cast_sum]
        apply Finset.sum_congr rfl
        intro c _
        rw [Pi.smul_apply, zsmul_eq_mul]
        push_cast
        rw [Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    convert hz using 2 with s

private theorem exists_nat_of_cast_eq_smul {ι : Type*} [Fintype ι] {b : ℕ}
    (v : ι → Fin b → ℤ) (q : ι → ℚ) (hqne : q ≠ 0)
    (hqker : ∑ s, q s • (fun i => (v s i : ℚ)) = 0) (x₀ : ι → ℝ) (hx₀0 : ∀ s, 0 ≤ x₀ s)
    (c : ℝ) (hc : ∀ s, (q s : ℝ) = c * x₀ s) :
    ∃ n : ι → ℕ, n ≠ 0 ∧ ∑ s, (n s : ℤ) • v s = 0 := by
  by_cases hc0 : 0 ≤ c
  · refine clear_den v q (fun s => ?_) hqker hqne
    have : (0 : ℝ) ≤ q s := by rw [hc s]; exact mul_nonneg hc0 (hx₀0 s)
    exact_mod_cast this
  · push Not at hc0
    refine clear_den v (-q) (fun s => ?_) ?_ (neg_ne_zero.mpr hqne)
    · rw [Pi.neg_apply, neg_nonneg]
      have : (q s : ℝ) ≤ 0 := by rw [hc s]; nlinarith [hx₀0 s]
      exact_mod_cast this
    · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hqker, neg_zero]

/-! ### The rational point in the nonneg integer-relation cone -/

private theorem rat_point {ι : Type*} [Fintype ι] {b : ℕ} (v : ι → Fin b → ℤ)
    (x : ι → ℝ) (hx0 : ∀ s, 0 ≤ x s) (hxne : x ≠ 0)
    (hsum : ∑ s, x s • (fun i => (v s i : ℝ)) = 0) :
    ∃ n : ι → ℕ, n ≠ 0 ∧ ∑ s, (n s : ℤ) • v s = 0 := by
  classical
  set w : ι → Fin b → ℝ := fun s i => (v s i : ℝ) with hw
  set P : (ι → ℝ) → Prop := fun y => (∀ s, 0 ≤ y s) ∧ y ≠ 0 ∧ (∑ s, y s • w s = 0) with hP
  set card : (ι → ℝ) → ℕ := fun y => (Finset.univ.filter (fun s => y s ≠ 0)).card with hcard
  obtain ⟨x₀, hx₀P, hx₀min⟩ : ∃ x₀, P x₀ ∧ ∀ y, P y → card x₀ ≤ card y := by
    have hQ : ∃ m, ∃ y, P y ∧ card y = m := ⟨card x, x, ⟨hx0, hxne, hsum⟩, rfl⟩
    obtain ⟨y, hyP, hyc⟩ := Nat.find_spec hQ
    refine ⟨y, hyP, fun z hzP => ?_⟩
    rw [hyc]
    exact Nat.find_le ⟨z, hzP, rfl⟩
  obtain ⟨hx₀0, hx₀ne, hx₀ker⟩ := hx₀P
  set T : Finset ι := Finset.univ.filter (fun s => x₀ s ≠ 0) with hT
  have hx₀pos : ∀ s ∈ T, 0 < x₀ s := by
    intro s hs
    simp only [hT, Finset.mem_filter] at hs
    exact lt_of_le_of_ne (hx₀0 s) (Ne.symm hs.2)
  have hx₀out : ∀ s ∉ T, x₀ s = 0 := by
    intro s hs
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact not_not.mp hs
  have hreduce := reduce w T x₀ hx₀pos hx₀out hx₀ker fun y hy0 hyne hyker =>
    hx₀min y ⟨hy0, hyne, hyker⟩
  have hx₀Tne : (fun s : T => x₀ s) ≠ 0 := by
    obtain ⟨s, hs⟩ : ∃ s, x₀ s ≠ 0 := Function.ne_iff.mp hx₀ne
    intro h
    exact hs (by simpa using congrFun h ⟨s, by simp [hT, hs]⟩)
  obtain ⟨q, hqne, hqT0, hqker⟩ := exists_rat_ker_of_finrank_pos v T <|
    lt_of_lt_of_eq Nat.one_pos ((finrank_ker_comboMap_rat_eq_real fun s : T => v s).trans
      (finrank_ker_comboMap_eq_one w T x₀ hx₀Tne hx₀out hx₀ker hreduce)).symm
  set u : ι → Fin b → ℚ := fun s i => (v s i : ℚ) with hu
  have hqker' : ∑ s, q s • u s = 0 := hqker
  set qr : ι → ℝ := fun s => (q s : ℝ) with hqr
  have hqrT : ∀ s ∉ T, qr s = 0 := by
    intro s hs
    simp [hqr, hqT0 s hs]
  have hqrker : ∑ s, qr s • w s = 0 := by
    have key : (fun i : Fin b => ((∑ s, q s • u s : Fin b → ℚ) i : ℝ)) = ∑ s, qr s • w s := by
      funext i
      rw [Finset.sum_apply, Rat.cast_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro s _
      rw [hqr, hw, Pi.smul_apply, Pi.smul_apply]
      simp only [hu, smul_eq_mul]
      push_cast
      ring
    rw [← key, hqker']
    funext i
    simp
  obtain ⟨c, hc⟩ := hreduce qr hqrT hqrker
  exact exists_nat_of_cast_eq_smul v q hqne hqker x₀ hx₀0 c fun s => by
    simpa [hqr] using congrFun hc s

/-- If no nonzero `n : ι → ℕ` has `∑ n_s v_s = 0`, then `∑ x_s v_s` has positive `ℓ¹` norm for
every nonnegative `x` with `∑ x_s = 1`. -/
theorem sum_abs_pos_of_sum_eq_one {ι : Type*} [Fintype ι] {b : ℕ} (v : ι → Fin b → ℤ)
    (hv : ∀ n : ι → ℕ, n ≠ 0 → ∑ s, n s • v s ≠ 0) {x : ι → ℝ} (hx0 : ∀ s, 0 ≤ x s)
    (hxsum : ∑ s, x s = 1) :
    0 < ∑ i, |(∑ s, x s • fun i => ((v s i : ℤ) : ℝ)) i| := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      0 ≤ |(∑ s, x s • fun i => ((v s i : ℤ) : ℝ)) i| := fun i _ => abs_nonneg _
  refine (Finset.sum_nonneg hnn).lt_of_ne fun h => ?_
  have hzero : ∑ s, x s • (fun i => ((v s i : ℤ) : ℝ)) = 0 := by
    funext i
    simpa using (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm i (Finset.mem_univ i)
  have hxne : x ≠ 0 := by
    rintro rfl
    simp at hxsum
  obtain ⟨n, hn0, hnsum⟩ := rat_point v x hx0 hxne hzero
  exact hv n hn0 hnsum

/-- The `ℓ¹` norm of `∑ (n_s / N) v_s` is `1 / N` times that of `∑ n_s v_s`. -/
theorem sum_abs_sum_div_smul_eq {ι : Type*} [Fintype ι] {b : ℕ} (v : ι → Fin b → ℤ)
    (n : ι → ℕ) {N : ℝ} (hN : 0 < N) :
    ∑ i, |(∑ s, ((n s : ℝ) / N) • fun i => ((v s i : ℤ) : ℝ)) i|
      = 1 / N * ∑ i, |(((∑ s, n s • v s) i : ℤ) : ℝ)| := by
  have hcast : ∀ i, (((∑ s, n s • v s) i : ℤ) : ℝ) = ∑ s, (n s : ℝ) * (v s i : ℝ) := by
    intro i
    rw [Finset.sum_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hval : (∑ s, ((n s : ℝ) / N) • fun i => ((v s i : ℤ) : ℝ)) i
      = 1 / N * (((∑ s, n s • v s) i : ℤ) : ℝ) := by
    rw [hcast i, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]

end LengthComparison

open LengthComparison in
/-- If no nonzero `n : ι → ℕ` has `∑ n_s v_s = 0`, then `c ∑ n_s ≤ ‖∑ n_s v_s‖₁` for some
`c > 0`. -/
theorem exists_pos_mul_sum_le_norm_sum {ι : Type*} [Fintype ι] {b : ℕ} (v : ι → Fin b → ℤ)
    (hv : ∀ n : ι → ℕ, n ≠ 0 → ∑ s, n s • v s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ι → ℕ,
      c * ∑ s, (n s : ℝ) ≤ ∑ i, |(((∑ s, n s • v s) i : ℤ) : ℝ)| := by
  classical
  set w : ι → Fin b → ℝ := fun s i => ((v s i : ℤ) : ℝ) with hw
  set g : (ι → ℝ) → ℝ := fun x => ∑ i, |(∑ s, x s • w s) i| with hg
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, fun n => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  set Δ : Set (ι → ℝ) := stdSimplex ℝ ι with hΔ
  have hΔcompact : IsCompact Δ := isCompact_stdSimplex ℝ ι
  have hΔne : Δ.Nonempty :=
    ⟨Pi.single (Classical.arbitrary ι) 1, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  have hgcont : Continuous g := by
    rw [hg]
    fun_prop
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := hΔcompact.exists_isMinOn hΔne hgcont.continuousOn
  refine ⟨g x₀, sum_abs_pos_of_sum_eq_one v hv hx₀mem.1 hx₀mem.2, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp
  obtain ⟨s₀, hs₀⟩ : ∃ s, n s ≠ 0 := Function.ne_iff.mp hn
  set N : ℝ := ∑ s, (n s : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.sum_pos' (fun s _ => Nat.cast_nonneg _)
      ⟨s₀, Finset.mem_univ s₀, by exact_mod_cast Nat.pos_of_ne_zero hs₀⟩
  set x : ι → ℝ := fun s => (n s : ℝ) / N with hx
  have hxmem : x ∈ Δ := by
    refine ⟨fun s => ?_, ?_⟩
    · positivity
    · rw [hx]
      simp only
      rw [← Finset.sum_div, div_self hNpos.ne']
  have hgx : g x₀ ≤ 1 / N * ∑ i, |(((∑ s, n s • v s) i : ℤ) : ℝ)| :=
    (hx₀min hxmem : g x₀ ≤ g x).trans_eq (sum_abs_sum_div_smul_eq v n hNpos)
  rw [div_mul_eq_mul_div, le_div_iff₀ hNpos] at hgx
  linarith


end BlockCountsUnitEquation
