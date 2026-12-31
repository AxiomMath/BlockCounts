/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Specialization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.FieldTheory.Tower
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Ring maps to number fields that compare heights with lattice norms

A ring map `τ : R → k` to a number field that sends only torsion of `Λ ≤ Rˣ` to roots of unity
compares heights with lattice norms on `Λ`: pick a `ℤ`-basis `v₁, …, v_r` of the image of the
lattice coordinates `φ`, lift it to `x₁, …, x_r ∈ Λ`, and write `τ x = ζ ∏ τ(xᵢ)^{eᵢ}` with `ζ`
a root of unity. Then `h(τ x)` and `∑ |eᵢ|` are comparable (the upper bound by subadditivity of
the height, the lower bound by `exists_pos_mul_sum_abs_le_logHeight₁_prod_zpow`), and `∑ |eᵢ|`
and `‖φ x‖₁` are comparable since the `vᵢ` are linearly independent.
-/

@[expose] public section

namespace BlockCountsUnitEquation.HeightsComparable

open NumberField Height

open Matrix in
/-- Coordinates in a linearly independent family of integer vectors are bounded by the `ℓ¹`-norm
of the vector they represent. -/
theorem exists_sum_abs_le_mul_sum_abs_sum_smul {r b : ℕ} (v : Fin r → Fin b → ℤ)
    (hv : LinearIndependent ℤ v) :
    ∃ D : ℤ, 0 ≤ D ∧ ∀ e : Fin r → ℤ, ∑ i, |e i| ≤ D * ∑ j, |(∑ i, e i • v i) j| := by
  set V : Matrix (Fin b) (Fin r) ℤ := Matrix.of fun j i => v i j
  have hVe : ∀ e : Fin r → ℤ, V *ᵥ e = ∑ i, e i • v i := by
    intro e; ext j
    simp [V, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj : ∀ e : Fin r → ℤ, V *ᵥ e = 0 → e = 0 := by
    intro e he
    rw [hVe] at he
    exact funext ((Fintype.linearIndependent_iff.mp hv) e he)
  set G := Vᵀ * V
  have hG : G.det ≠ 0 := by
    intro h0
    obtain ⟨e, he0, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply he0 (hinj e _)
    have : (V *ᵥ e) ⬝ᵥ (V *ᵥ e) = 0 := by
      have h1 : e ⬝ᵥ (G *ᵥ e) = 0 := by rw [he, dotProduct_zero]
      rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.mp this
  set W := G.adjugate * Vᵀ
  have hW : ∀ e, W *ᵥ (V *ᵥ e) = G.det • e := by
    intro e
    rw [mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, smul_mulVec, one_mulVec]
  refine ⟨∑ i, ∑ j, |W i j|, by positivity, fun e => ?_⟩
  rw [← hVe]
  set y := V *ᵥ e
  have hi : ∀ i, |e i| ≤ ∑ j, |W i j| * ∑ j', |y j'| := by
    intro i
    have h1 : |e i| ≤ |G.det * e i| := by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hG)
    have h2 : G.det * e i = ∑ j, W i j * y j := by
      have := congrFun (hW e) i
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [← this]; rfl
    rw [h2] at h1
    refine h1.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    gcongr with j
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (abs_nonneg _)
  calc ∑ i, |e i| ≤ ∑ i, ∑ j, |W i j| * ∑ j', |y j'| := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp_rw [Finset.sum_mul]

/-- The `ℓ¹`-norm of an integer combination `∑ eᵢ vᵢ` is at most `(∑ᵢ ‖vᵢ‖₁) ∑ |eᵢ|`. -/
theorem sum_abs_sum_smul_le {r b : ℕ} (v : Fin r → Fin b → ℤ) (e : Fin r → ℤ) :
    ∑ j, |(∑ i, e i • v i) j| ≤ (∑ i, ∑ j, |v i j|) * ∑ i, |e i| := by
  calc ∑ j, |(∑ i, e i • v i) j| ≤ ∑ j, ∑ i, |e i| * |v i j| := by
        gcongr with j
        rw [Finset.sum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ = ∑ i, |e i| * ∑ j, |v i j| := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, |e i| * ∑ i', ∑ j, |v i' j| := by
        gcongr with i
        exact Finset.single_le_sum (f := fun i => ∑ j, |v i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

section LowerBound

variable {k : Type} [Field k] [NumberField k]

/-- `log (max a 1) = max (log a) 0` for `a > 0`. -/
theorem log_max_one_eq_max_log_zero {a : ℝ} (ha : 0 < a) :
    Real.log (max a 1) = max (Real.log a) 0 := by
  rcases le_or_gt a 1 with h | h
  · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos (le_of_lt ha) h)]
  · rw [max_eq_left h.le, max_eq_left (Real.log_nonneg h.le)]

/-- The logarithmic height of `x ≠ 0` as a sum of positive parts of `log |x|_v` over the
infinite places and a finite set `S` of finite places outside which `|x|_w = 1`. -/
theorem logHeight₁_eq_sum_posPart (x : k) (hx : x ≠ 0) (S : Finset (FinitePlace k))
    (hS : ∀ w : FinitePlace k, w ∉ S → w x = 1) :
    logHeight₁ (x : k) =
      (∑ v : InfinitePlace k, max ((v.mult : ℝ) * Real.log (v x)) 0)
        + ∑ w ∈ S, max (Real.log (w x)) 0 := by
  have hxv : ∀ v : InfinitePlace k, 0 < v x := fun v => by
    rw [InfinitePlace.coe_apply]; exact AbsoluteValue.pos v.1 hx
  have hxw : ∀ w : FinitePlace k, 0 < w x := fun w => by
    rw [FinitePlace.coe_apply]; exact AbsoluteValue.pos w.1 hx
  rw [logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq]
  have hfin : (∏ᶠ w : FinitePlace k, max (w x) 1) = ∏ w ∈ S, max (w x) 1 :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
      by_contra fun hwS => hw (by simp [hS w hwS])
  rw [hfin, Real.log_mul (by positivity) (by positivity)]
  have hpos : ∀ v : InfinitePlace k, 0 < max (v x) 1 := fun _ => lt_max_of_lt_right one_pos
  have hposf : ∀ w : FinitePlace k, 0 < max (w x) 1 := fun _ => lt_max_of_lt_right one_pos
  congr 1
  · rw [Real.log_prod (fun v _ => pow_ne_zero _ (hpos v).ne')]
    apply Finset.sum_congr rfl
    intro v _
    rw [Real.log_pow, log_max_one_eq_max_log_zero (hxv v)]
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  · rw [Real.log_prod (fun w _ => (hposf w).ne')]
    apply Finset.sum_congr rfl
    intro w _
    rw [log_max_one_eq_max_log_zero (hxw w)]

/-- `max a 0 = ½ |a| + ½ a`. -/
theorem max_zero_eq_half_abs_add_half (a : ℝ) : max a 0 = (1/2) * |a| + (1/2) * a := by
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h.le, abs_of_neg h]
    ring

/-- If `∑ f = 0`, then `∑ max f 0 = ½ ∑ |f|`. -/
theorem sum_max_eq_half_sum_abs {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s, max (f i) 0 = (1/2) * ∑ i ∈ s, |f i| := by
  rw [Finset.sum_congr rfl fun i _ => max_zero_eq_half_abs_add_half (f i), Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, h, mul_zero, add_zero]

/-- The product formula in additive form: the height of `x ≠ 0` is half the sum of the
`|log |x|_v|` (weighted at infinite places) over the infinite places and a finite set `S` of finite
places outside which `|x|_w = 1`. -/
theorem logHeight₁_eq_half_sum_abs_log (x : k) (hx : x ≠ 0) (S : Finset (FinitePlace k))
    (hS : ∀ w : FinitePlace k, w ∉ S → w x = 1) :
    logHeight₁ x = (1/2) * ((∑ v : InfinitePlace k, |(v.mult : ℝ) * Real.log (v x)|)
      + ∑ w ∈ S, |Real.log (w x)|) := by
  have hsign : (∑ v : InfinitePlace k, (v.mult : ℝ) * Real.log (v x))
      + ∑ w ∈ S, Real.log (w x) = 0 := by
    have hpf := NumberField.prod_abs_eq_one (K := k) hx
    have hfinprod : (∏ᶠ w : FinitePlace k, w x) = ∏ w ∈ S, w x :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw => by_contra fun hwS => hw (hS w hwS)
    rw [hfinprod] at hpf
    have hlog := congrArg Real.log hpf
    rw [Real.log_one, Real.log_mul
      (Finset.prod_pos fun v _ => pow_pos (AbsoluteValue.pos v.1 hx) _).ne'
      (Finset.prod_pos fun w _ => AbsoluteValue.pos w.1 hx).ne'] at hlog
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (AbsoluteValue.pos v.1 hx).ne'),
      Real.log_prod (fun w _ => (AbsoluteValue.pos w.1 hx).ne')] at hlog
    simp only [Real.log_pow] at hlog
    convert hlog using 2
  rw [logHeight₁_eq_sum_posPart x hx S hS]
  simp only [max_zero_eq_half_abs_add_half, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

omit [NumberField k] in
/-- `log |∏ γᵢ^{eᵢ}| = ∑ eᵢ log |γᵢ|` for an absolute value on `k`. -/
theorem log_absoluteValue_prod_zpow {r : ℕ} (v : AbsoluteValue k ℝ) (γ : Fin r → kˣ)
    (e : Fin r → ℤ) :
    Real.log (v ((∏ i, γ i ^ e i : kˣ) : k)) = ∑ i, (e i : ℝ) * Real.log (v (γ i : k)) := by
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  rw [Real.log_prod fun i _ => (zpow_pos (v.pos (γ i).ne_zero) _).ne']
  simp only [Real.log_zpow]

/-- A finite place that is trivial on each `γᵢ` is trivial on `∏ γᵢ^{eᵢ}`. -/
theorem finitePlace_prod_zpow_eq_one {r : ℕ} {w : FinitePlace k} {γ : Fin r → kˣ}
    (hw : ∀ i, w (γ i : k) = 1) (e : Fin r → ℤ) : w ((∏ i, γ i ^ e i : kˣ) : k) = 1 := by
  rw [show ((∏ i, γ i ^ e i : kˣ) : k) = ∏ i, (γ i : k) ^ (e i) by push_cast; rfl, map_prod]
  exact Finset.prod_eq_one fun i _ => by
    rw [FinitePlace.coe_apply, map_zpow₀, ← FinitePlace.coe_apply, hw i, one_zpow]

/-- A finite place is the norm of the embedding into the completion at its maximal ideal. -/
theorem finitePlace_apply_eq_norm_embedding (w : FinitePlace k) (x : k) :
    w x = ‖(FinitePlace.embedding w.maximalIdeal) x‖ := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rfl

/-- The valuation of the embedding into the completion is the adic valuation. -/
theorem valued_embedding_eq_valuation (w : FinitePlace k) (x : k) :
    Valued.v ((FinitePlace.embedding w.maximalIdeal) x) = w.maximalIdeal.valuation k x := by
  rw [FinitePlace.embedding_apply]
  exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.maximalIdeal x

/-- An element of absolute value at most one at every finite place is integral. -/
theorem isIntegral_of_forall_finitePlace_le_one (y : k)
    (h : ∀ w : FinitePlace k, w y ≤ 1) : IsIntegral ℤ y := by
  have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 k), v.valuation k y ≤ 1 := by
    intro v
    have hw : (FinitePlace.mk v) y ≤ 1 := h (FinitePlace.mk v)
    rw [finitePlace_apply_eq_norm_embedding (FinitePlace.mk v) y] at hw
    rwa [← FinitePlace.maximalIdeal_mk v, ← valued_embedding_eq_valuation (FinitePlace.mk v) y,
      ← Valued.toNormedField.norm_le_one_iff]
  obtain ⟨z, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one k y hval
  exact z.isIntegral.map_of_comp_eq (RingHom.id ℤ) (algebraMap (𝓞 k) k) (by ext n; simp)

/-- A unit of absolute value one at every place is a root of unity (Kronecker). -/
theorem exists_pow_eq_one_of_forall_place_eq_one (x : kˣ)
    (hinf : ∀ v : InfinitePlace k, v (x : k) = 1)
    (hfin : ∀ w : FinitePlace k, w (x : k) = 1) :
    ∃ m : ℕ, 0 < m ∧ (x : k) ^ m = 1 := by
  obtain ⟨m, hm, hxm⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one k ℂ
    (isIntegral_of_forall_finitePlace_le_one _ fun w => (hfin w).le)
    ((NumberField.InfinitePlace.eq_iff_eq (x : k) 1).mp hinf)
  exact ⟨m, hm, hxm⟩

/-- An injective linear map `ℝ^r → ℝ^T` is bounded below in the `ℓ¹`-norms. -/
theorem exists_pos_mul_sum_abs_le_sum_abs_of_injective {r : ℕ} {T : Type*} [Fintype T]
    [Nonempty T]
    (Φ : (Fin r → ℝ) →ₗ[ℝ] (T → ℝ)) (hΦ : Function.Injective Φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : Fin r → ℝ,
      c * ∑ i, |e i| ≤ ∑ t, |Φ e t| := by
  obtain ⟨K, hK, hAL⟩ := (LinearMap.injective_iff_antilipschitz Φ).mp hΦ
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    refine ⟨1, one_pos, fun e => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg (fun t _ => abs_nonneg _)
  have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  refine ⟨((r : ℝ) * K)⁻¹, by positivity, ?_⟩
  intro e
  have h := hAL.le_mul_nnNorm (map_zero Φ) e
  have hnorm : ‖e‖ ≤ (K : ℝ) * ‖Φ e‖ := by exact_mod_cast h
  have hsum_le : ∑ i, |e i| ≤ (r : ℝ) * ‖e‖ := by
    calc ∑ i, |e i| ≤ ∑ _i : Fin r, ‖e‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm e i
      _ = (r : ℝ) * ‖e‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle_sum : ‖Φ e‖ ≤ ∑ t, |Φ e t| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun t =>
      Finset.single_le_sum (f := fun t => |Φ e t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  have hstep : ((r : ℝ) * K)⁻¹ * ∑ i, |e i| ≤ ‖Φ e‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ∑ i, |e i| ≤ (r : ℝ) * ‖e‖ := hsum_le
      _ ≤ (r : ℝ) * ((K : ℝ) * ‖Φ e‖) := mul_le_mul_of_nonneg_left hnorm hrpos'.le
      _ = (r : ℝ) * K * ‖Φ e‖ := by ring
  exact hstep.trans hle_sum

/-- Reals whose fractional parts lie in the same cell of width `1 / K` differ by an integer up to
an error below `1 / K`. -/
theorem abs_sub_sub_floor_sub_lt {x y : ℝ} {K : ℕ} (hK : 0 < K)
    (h : ⌊(K : ℝ) * Int.fract x⌋ = ⌊(K : ℝ) * Int.fract y⌋) :
    |y - x - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| < 1 / K := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hla := Int.floor_le ((K : ℝ) * Int.fract x)
  have hua := Int.lt_floor_add_one ((K : ℝ) * Int.fract x)
  have hlb := Int.floor_le ((K : ℝ) * Int.fract y)
  have hub := Int.lt_floor_add_one ((K : ℝ) * Int.fract y)
  rw [h] at hla hua
  have hd : |(K : ℝ) * Int.fract y - K * Int.fract x| < 1 :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  have hkey : y - x - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) = Int.fract y - Int.fract x := by
    simp only [Int.fract]
    push_cast
    ring
  rwa [hkey, lt_div_iff₀ hKR, ← abs_of_pos hKR, ← abs_mul, mul_comm, mul_sub]

/-- Dirichlet's simultaneous approximation, by pigeonhole. -/
theorem exists_nat_mul_near_int {r : ℕ} (g : Fin r → ℝ) (K : ℕ) (hK : 0 < K) :
    ∃ (m : ℕ) (e : Fin r → ℤ), 1 ≤ m ∧ m ≤ K ^ r ∧ ∀ i, |g i * m - e i| < 1 / K := by
  classical
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have hbound : ∀ (k : ℕ) (i : Fin r),
      0 ≤ ⌊(K : ℝ) * Int.fract (g i * k)⌋ ∧ ⌊(K : ℝ) * Int.fract (g i * k)⌋ < (K : ℤ) := by
    intro k i
    have h1 : (0:ℝ) ≤ (K:ℝ) * Int.fract (g i * k) :=
      mul_nonneg (le_of_lt hKR) (Int.fract_nonneg _)
    have h2 : (K:ℝ) * Int.fract (g i * k) < K :=
      (mul_lt_mul_of_pos_left (Int.fract_lt_one _) hKR).trans_eq (mul_one _)
    exact ⟨Int.le_floor.2 (by exact_mod_cast h1), Int.floor_lt.2 (by exact_mod_cast h2)⟩
  set cell : ℕ → (Fin r → Fin K) := fun k i =>
    ⟨(⌊(K : ℝ) * Int.fract (g i * k)⌋).toNat, by
      have h := hbound k i; omega⟩ with hcell
  have hcard : (Finset.univ : Finset (Fin r → Fin K)).card < (Finset.range (K ^ r + 1)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_range, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨k₁, hk1, k₂, hk2, hne, hcell_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := cell) (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_range] at hk1 hk2
  have core : ∀ a b : ℕ, a < K ^ r + 1 → b < K ^ r + 1 → a < b → (∀ i, cell a i = cell b i) →
      ∃ (m : ℕ) (e : Fin r → ℤ), 1 ≤ m ∧ m ≤ K ^ r ∧ ∀ i, |g i * m - e i| < 1 / K := by
    intro a b ha hb hab hcellab
    refine ⟨b - a, fun i => ⌊g i * b⌋ - ⌊g i * a⌋, by omega, by omega, fun i => ?_⟩
    have ha' := hbound a i
    have hb' := hbound b i
    have hflooreq : ⌊(K : ℝ) * Int.fract (g i * a)⌋ = ⌊(K : ℝ) * Int.fract (g i * b)⌋ := by
      have hfin : (⟨(⌊(K : ℝ) * Int.fract (g i * a)⌋).toNat, by omega⟩ : Fin K)
           = (⟨(⌊(K : ℝ) * Int.fract (g i * b)⌋).toNat, by omega⟩ : Fin K) := hcellab i
      rw [Fin.ext_iff] at hfin
      have := congrArg (Nat.cast : ℕ → ℤ) hfin
      simp only [Int.toNat_of_nonneg ha'.1, Int.toNat_of_nonneg hb'.1] at this
      exact_mod_cast this
    rw [Nat.cast_sub hab.le, mul_sub]
    exact abs_sub_sub_floor_sub_lt hK hflooreq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact core k₁ k₂ hk1 hk2 hlt (fun i => congrFun hcell_eq i)
  · exact core k₂ k₁ hk2 hk1 hgt (fun i => (congrFun hcell_eq i).symm)

/-- If `∑ gᵢ wᵢ = 0` and `g i * m` lies within `ε` of the integer `e i` for all `i`, then
`|∑ eᵢ wᵢ| ≤ ε ∑ |wᵢ|`. -/
theorem abs_sum_mul_le_of_abs_sub_lt {r : ℕ} {g w : Fin r → ℝ} (hg : ∑ i, g i * w i = 0)
    (m : ℝ) {e : Fin r → ℤ} {ε : ℝ} (he : ∀ i, |g i * m - e i| < ε) :
    |∑ i, (e i : ℝ) * w i| ≤ ε * ∑ i, |w i| := by
  have hzero : ∑ i, (e i : ℝ) * w i = ∑ i, ((e i : ℝ) - m * g i) * w i := by
    have hexp : ∑ i, ((e i : ℝ) - m * g i) * w i
        = (∑ i, (e i : ℝ) * w i) - ∑ i, m * (g i * w i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, ← Finset.mul_sum, hg, mul_zero, sub_zero]
  rw [hzero, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_sub_comm, mul_comm]
  exact (he i).le

/-- Dirichlet approximation of a real relation `∑ gᵢ vᵢ = 0` by integer vectors `e` with small
`∑ₜ |∑ᵢ eᵢ vᵢₜ|`. -/
theorem exists_sum_abs_sum_le_of_sum_mul_eq_zero {T : Type*} [Fintype T] {r : ℕ}
    {v : Fin r → T → ℝ} {g : Fin r → ℝ} (hg : ∀ t, ∑ i, g i * v i t = 0) (K : ℕ) (hK : 0 < K) :
    ∃ (m : ℕ) (e : Fin r → ℤ), 1 ≤ m ∧
      ∑ t, |∑ i, (e i : ℝ) * v i t| ≤ (∑ t, ∑ i, |v i t|) / K ∧
      ∀ i, |g i * m - e i| < 1 / K := by
  obtain ⟨m, e, hm1, -, he⟩ := exists_nat_mul_near_int g K hK
  refine ⟨m, e, hm1, ?_, he⟩
  calc ∑ t, |∑ i, (e i : ℝ) * v i t| ≤ ∑ t, (1 / K) * ∑ i, |v i t| :=
        Finset.sum_le_sum fun t _ => abs_sum_mul_le_of_abs_sub_lt (hg t) m he
    _ = (∑ t, ∑ i, |v i t|) / K := by rw [← Finset.mul_sum]; ring

/-- A finite set of integer vectors has uniformly bounded coordinates. -/
theorem exists_forall_natAbs_le_of_finite {r : ℕ} {s : Set (Fin r → ℤ)} (hs : s.Finite) :
    ∃ N : ℕ, ∀ e ∈ s, ∀ i, (e i).natAbs ≤ N :=
  ⟨hs.toFinset.sup fun e => Finset.univ.sup fun i => (e i).natAbs, fun e he i =>
    (Finset.le_sup (f := fun i => (e i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun e => Finset.univ.sup fun i => (e i).natAbs)
        (hs.mem_toFinset.2 he))⟩

/-- If every `1 / K` admits a simultaneous approximation `g i * m ≈ e i` by a pair `(m, e)` from a
finite set `s`, some pair of `s` solves `g i * m = e i` exactly. -/
theorem exists_mem_forall_mul_eq_of_forall_abs_sub_lt {r : ℕ} {g : Fin r → ℝ}
    {s : Set (ℕ × (Fin r → ℤ))} (hs : s.Finite)
    (h : ∀ K : ℕ, 0 < K → ∃ p ∈ s, ∀ i, |g i * p.1 - p.2 i| < 1 / K) :
    ∃ p ∈ s, ∀ i, g i * p.1 = p.2 i := by
  by_contra hcon
  push Not at hcon
  have hfin : ∀ p ∈ s, {K : ℕ | ∀ i, |g i * p.1 - p.2 i| < 1 / K}.Finite := by
    intro p hp
    obtain ⟨i, hi⟩ := hcon p hp
    have hpos : 0 < |g i * p.1 - p.2 i| := abs_pos.2 (sub_ne_zero.2 hi)
    refine (Set.finite_Iic ⌈1 / |g i * p.1 - p.2 i|⌉₊).subset fun K hK => Set.mem_Iic.2 ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · exact Nat.zero_le _
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
    have h1 : (K : ℝ) ≤ 1 / |g i * p.1 - p.2 i| := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact ((lt_div_iff₀ hKR).1 (hK i)).le
    exact_mod_cast h1.trans (Nat.le_ceil _)
  obtain ⟨B, hB⟩ := (hs.biUnion hfin).bddAbove
  obtain ⟨p, hp, hpB⟩ := h (B + 1) B.succ_pos
  have := hB (Set.mem_biUnion (y := B + 1) hp hpB)
  omega

/-- Pairs `(m, e)` with `1 ≤ m ≤ M` and the coordinates of `e` bounded by `N` are finitely many. -/
theorem finite_setOf_le_and_natAbs_le (r M N : ℕ) :
    {p : ℕ × (Fin r → ℤ) | 1 ≤ p.1 ∧ p.1 ≤ M ∧ ∀ i, (p.2 i).natAbs ≤ N}.Finite := by
  apply Set.Finite.subset (Set.Finite.prod (Set.finite_Iic M)
    (Set.Finite.pi (fun _ : Fin r => Set.finite_Icc (-(N:ℤ)) N)))
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  refine ⟨hp.2.1, ?_⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have := hp.2.2 i
  omega

/-- Real vectors whose integer combinations of bounded `ℓ¹`-norm are finitely many are linearly
independent over `ℝ`. -/
theorem linearIndependent_of_finite_setOf_sum_abs_le {T : Type*} [Fintype T] {r : ℕ}
    (v : Fin r → T → ℝ)
    (hfin : ∀ R : ℝ, {e : Fin r → ℤ | ∑ t, |∑ i, (e i : ℝ) * v i t| ≤ R}.Finite) :
    LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hg0⟩ := hcon
  have hpt : ∀ t, ∑ i, g i * v i t = 0 := fun t => by
    simpa [Pi.smul_apply] using congrFun hg t
  set C : ℝ := ∑ t, ∑ i, |v i t|
  obtain ⟨N, hN⟩ := exists_forall_natAbs_le_of_finite (hfin 1)
  have hgi0 : 0 < |g i₀| := abs_pos.2 hg0
  set M := ⌈((N : ℝ) + 1) / |g i₀|⌉₊
  obtain ⟨p, ⟨hp1, -, -⟩, hp⟩ := exists_mem_forall_mul_eq_of_forall_abs_sub_lt
      (finite_setOf_le_and_natAbs_le r M N) fun K hK => by
    obtain ⟨m, e, hm1, hφe, hdi⟩ := exists_sum_abs_sum_le_of_sum_mul_eq_zero hpt (K + ⌈C⌉₊)
      (by omega)
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    have hK' : (0 : ℝ) < (K + ⌈C⌉₊ : ℕ) := by exact_mod_cast (by omega : 0 < K + ⌈C⌉₊)
    have hCK : C ≤ (K + ⌈C⌉₊ : ℕ) := by
      push_cast; linarith [Nat.le_ceil C, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have heN := hN e (hφe.trans ((div_le_one hK').2 hCK))
    have hK1 : (1 : ℝ) / (K + ⌈C⌉₊ : ℕ) ≤ 1 := by
      rw [div_le_one hK']; exact_mod_cast (by omega : 1 ≤ K + ⌈C⌉₊)
    have hmM : m ≤ M := by
      have heN0 : |(e i₀ : ℝ)| ≤ N := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast heN i₀
      have := abs_sub_abs_le_abs_sub (g i₀ * m) ((e i₀ : ℤ) : ℝ)
      rw [abs_mul, Nat.abs_cast] at this
      have hmle : (m : ℝ) ≤ ((N : ℝ) + 1) / |g i₀| := by
        rw [le_div_iff₀ hgi0]; linarith [hdi i₀]
      have : m ≤ ⌈((N : ℝ) + 1) / |g i₀|⌉₊ := by exact_mod_cast hmle.trans (Nat.le_ceil _)
      exact this
    exact ⟨(m, e), ⟨hm1, hmM, heN⟩, fun i => (hdi i).trans_le
      (one_div_le_one_div_of_le hKR (by exact_mod_cast Nat.le_add_right K ⌈C⌉₊))⟩
  have hrel : ∀ t, ∑ i, (p.2 i : ℝ) * v i t = 0 := fun t => by
    have : ∑ i, (p.2 i : ℝ) * v i t = (p.1 : ℝ) * ∑ i, g i * v i t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← hp i]; ring
    rw [this, hpt t, mul_zero]
  have hmul : ∀ k : ℕ, ∑ t, |∑ i, (((k : ℤ) * p.2 i : ℤ) : ℝ) * v i t| = 0 := fun k =>
    Finset.sum_eq_zero fun t _ => by
      have h1 : ∑ i, (((k : ℤ) * p.2 i : ℤ) : ℝ) * v i t = (k : ℝ) * ∑ i, (p.2 i : ℝ) * v i t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [h1, hrel t, mul_zero, abs_zero]
  have hj : p.2 i₀ ≠ 0 := fun h0 =>
    mul_ne_zero hg0 (Nat.cast_ne_zero.2 (by omega : p.1 ≠ 0)) (by rw [hp i₀, h0, Int.cast_zero])
  have hbd := hN (fun i => ((N + 1 : ℕ) : ℤ) * p.2 i) ((hmul (N + 1)).le.trans zero_le_one) i₀
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hbd
  have := Nat.le_mul_of_pos_right (N + 1) (Int.natAbs_pos.2 hj)
  omega

end LowerBound

/-- If no nontrivial product `∏ γᵢ^{eᵢ}` is torsion, then `e ↦ ∏ γᵢ^{eᵢ}` is injective. -/
theorem injective_prod_zpow {G : Type*} [CommGroup G] {r : ℕ} (γ : Fin r → G)
    (hγ : ∀ e : Fin r → ℤ, ∀ m : ℕ, 0 < m → (∏ i, γ i ^ e i) ^ m = 1 → e = 0) :
    Function.Injective fun e : Fin r → ℤ => ∏ i, γ i ^ e i := by
  intro e₁ e₂ (h : ∏ i, γ i ^ e₁ i = ∏ i, γ i ^ e₂ i)
  refine sub_eq_zero.mp (hγ (e₁ - e₂) 1 one_pos ?_)
  simp only [pow_one, Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h,
    mul_inv_cancel]

/-- **Lower height bound on a torsion-free family** (the analytic core): if no nontrivial product
`∏ γᵢ^{eᵢ}` is a root of unity, then `h(∏ γᵢ^{eᵢ}) ≥ c ∑ |eᵢ|` for some `c > 0`. -/
theorem exists_pos_mul_sum_abs_le_logHeight₁_prod_zpow {k : Type} [Field k] [NumberField k]
    {r : ℕ} (γ : Fin r → kˣ)
    (hγ : ∀ e : Fin r → ℤ, ∀ m : ℕ, 0 < m → (∏ i, γ i ^ e i) ^ m = 1 → e = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : Fin r → ℤ,
      c * ∑ i, |(e i : ℝ)| ≤ logHeight₁ ((∏ i, γ i ^ e i : kˣ) : k) := by
  classical
  have hγfin : ∀ i, (Function.mulSupport fun w : FinitePlace k => w (γ i : k)).Finite :=
    fun i => FinitePlace.hasFiniteMulSupport (γ i).ne_zero
  set S : Finset (FinitePlace k) := Finset.univ.biUnion fun i => (hγfin i).toFinset
  have hwout : ∀ (w : FinitePlace k) (i : Fin r), w ∉ S → w (γ i : k) = 1 := fun w i hw =>
    of_not_not fun hne1 =>
      hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (hγfin i).mem_toFinset.2 hne1⟩)
  let lam : kˣ → (InfinitePlace k ⊕ ↥S → ℝ) := fun u t =>
    match t with
    | Sum.inl v => (v.mult : ℝ) * Real.log (v (u : k))
    | Sum.inr w => Real.log (w.1 (u : k))
  have lam_prod' : ∀ (e : Fin r → ℤ), lam (∏ i, γ i ^ e i) = ∑ i, (e i : ℝ) • lam (γ i) := by
    intro e; funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    cases t with
    | inl v =>
      simp only [lam, InfinitePlace.coe_apply, log_absoluteValue_prod_zpow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    | inr w => simp only [lam, FinitePlace.coe_apply, log_absoluteValue_prod_zpow]
  let Φ := Fintype.linearCombination ℝ fun i => lam (γ i)
  have hΦeq : ∀ e : Fin r → ℝ, Φ e = ∑ i, e i • lam (γ i) := fun e => rfl
  have hcomb : ∀ e : Fin r → ℤ, logHeight₁ ((∏ i, γ i ^ e i : kˣ) : k)
      = (1/2) * ∑ t, |Φ (fun i => (e i : ℝ)) t| := by
    intro e
    rw [logHeight₁_eq_half_sum_abs_log _ (Units.ne_zero _) S fun w hw =>
        finitePlace_prod_zpow_eq_one (fun i => hwout w i hw) e, hΦeq, ← lam_prod',
      Fintype.sum_sum_type, ← Finset.sum_coe_sort S]
  have hlin : LinearIndependent ℝ (fun i => lam (γ i)) := by
    apply linearIndependent_of_finite_setOf_sum_abs_le
    intro R
    have hinj : Set.InjOn (fun e : Fin r → ℤ => ((∏ i, γ i ^ e i : kˣ) : k)) Set.univ :=
      fun _ _ _ _ h => injective_prod_zpow γ hγ (Units.ext h)
    refine ((NumberField.finite_setOfPred_logHeight₁_le k (R / 2)).preimage
      (hinj.mono (Set.subset_univ _))).subset ?_
    intro e he
    simp only [Set.mem_ofPred_eq] at he ⊢
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hcomb e]
    have : ∑ t, |Φ (fun i => (e i : ℝ)) t| = ∑ t, |∑ i, (e i : ℝ) * lam (γ i) t| :=
      Finset.sum_congr rfl fun t _ => by rw [hΦeq, Finset.sum_apply]; simp [smul_eq_mul]
    rw [this]
    linarith
  obtain ⟨c₀, hc₀pos, hc₀⟩ :=
    exists_pos_mul_sum_abs_le_sum_abs_of_injective Φ hlin.fintypeLinearCombination_injective
  refine ⟨c₀ / 2, by positivity, fun e => ?_⟩
  rw [hcomb e]
  linarith [hc₀ fun i => (e i : ℝ)]

variable {k : Type} [Field k] [NumberField k]

/-- A root of unity has height zero. -/
theorem logHeight₁_eq_zero_of_pow_eq_one {ζ : k} {n : ℕ} (hn : 0 < n) (h : ζ ^ n = 1) :
    logHeight₁ ζ = 0 := by
  have := logHeight₁_pow ζ n
  rw [h, logHeight₁_one] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (Nat.cast_ne_zero.2 hn.ne')

/-- `h(∏ γᵢ^{eᵢ}) ≤ (∑ᵢ h(γᵢ)) ∑ |eᵢ|`. -/
theorem logHeight₁_prod_zpow_le {r : ℕ} (γ : Fin r → kˣ) (e : Fin r → ℤ) :
    logHeight₁ ((∏ i, γ i ^ e i : kˣ) : k) ≤
      (∑ i, logHeight₁ (γ i : k)) * ∑ i, |(e i : ℝ)| := by
  push_cast
  refine (logHeight₁_prod_le _ _).trans ?_
  simp_rw [logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |(e i : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)) (zero_le_logHeight₁ _)

/-- If `h ≤ H E`, `E ≤ D S`, `S ≤ M E` and `c E ≤ h`, then `h` and `S` are comparable with the
constant `H D + M / c + 1`. -/
theorem le_mul_and_le_mul_of_le_mul {h E S H D M c : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hh : 0 ≤ h) (hS : 0 ≤ S) (hhE : h ≤ H * E) (hES : E ≤ D * S)
    (hSE : S ≤ M * E) (hEh : c * E ≤ h) :
    h ≤ (H * D + M / c + 1) * S ∧ S ≤ (H * D + M / c + 1) * h := by
  have hMc : 0 ≤ M / c := div_nonneg hM hc.le
  have hE : E ≤ h / c := by rw [le_div_iff₀ hc]; linarith
  constructor
  · calc h ≤ H * (D * S) := hhE.trans (mul_le_mul_of_nonneg_left hES hH)
      _ ≤ (H * D + M / c + 1) * S := by nlinarith [mul_nonneg hMc hS]
  · calc S ≤ M * (h / c) := hSE.trans (mul_le_mul_of_nonneg_left hE hM)
      _ = M / c * h := by ring
      _ ≤ (H * D + M / c + 1) * h :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hH hD]) hh

/-- Multiplying by a unit of height zero does not change the height. -/
theorem logHeight₁_units_mul_of_logHeight₁_eq_zero {ζ : kˣ} (hζ : logHeight₁ (ζ : k) = 0)
    (y : k) : logHeight₁ ((ζ : k) * y) = logHeight₁ y := by
  refine le_antisymm ?_ ?_
  · have := logHeight₁_mul_le (ζ : k) y
    rwa [hζ, zero_add] at this
  · have := logHeight₁_mul_le ((ζ⁻¹ : kˣ) : k) ((ζ : k) * y)
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      Units.val_inv_eq_inv_val, logHeight₁_inv, hζ, zero_add] at this

/-- A homomorphism `φ : G → ℤᵇ` has a family `xs` whose images `v` form a basis of its range, so
every `x` is `∏ xsᵢ^{eᵢ}` modulo `ker φ`, with `φ x = ∑ eᵢ vᵢ`. -/
theorem exists_linearIndependent_decomposition {G : Type*} [CommGroup G] {b : ℕ}
    (φ : G →* Multiplicative (Fin b → ℤ)) :
    ∃ (r : ℕ) (v : Fin r → Fin b → ℤ) (xs : Fin r → G), LinearIndependent ℤ v ∧
      (∀ e : Fin r → ℤ, Multiplicative.toAdd (φ (∏ i, xs i ^ e i)) = ∑ i, e i • v i) ∧
      ∀ x : G, ∃ e : Fin r → ℤ, Multiplicative.toAdd (φ x) = ∑ i, e i • v i ∧
        x * (∏ i, xs i ^ e i)⁻¹ ∈ φ.ker := by
  let f : Additive G →+ (Fin b → ℤ) := MonoidHom.toAdditive φ
  let N : Submodule ℤ (Fin b → ℤ) := AddSubgroup.toIntSubmodule f.range
  obtain ⟨r, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin b)) N
  let v : Fin r → Fin b → ℤ := fun i => (B i : Fin b → ℤ)
  have hmem : ∀ i, ∃ x : G, Multiplicative.toAdd (φ x) = v i := fun i => by
    obtain ⟨x, hx⟩ := (B i).2
    exact ⟨Additive.toMul x, hx⟩
  choose xs hxs using hmem
  have hφprod : ∀ e : Fin r → ℤ,
      Multiplicative.toAdd (φ (∏ i, xs i ^ e i)) = ∑ i, e i • v i :=
    fun e => by simp [map_prod, map_zpow, toAdd_prod, toAdd_zpow, hxs]
  refine ⟨r, v, xs, B.linearIndependent.map' N.subtype N.ker_subtype, hφprod, fun x => ?_⟩
  have hx : Multiplicative.toAdd (φ x) ∈ N := ⟨Additive.ofMul x, rfl⟩
  let e : Fin r → ℤ := fun i => B.repr ⟨_, hx⟩ i
  have he : Multiplicative.toAdd (φ x) = ∑ i, e i • v i := by
    have h := congrArg Subtype.val (B.sum_repr ⟨_, hx⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  refine ⟨e, he, ?_⟩
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, hφprod, ← he, toAdd_one, add_neg_cancel]

/-- A ring map `τ : R → k` to a number field that is injective modulo torsion on `Λ ≤ Rˣ` (only
torsion maps to roots of unity) compares heights with lattice norms on `Λ`. -/
theorem isHeightComparable_of_pow_eq_one' {R : Type*} [CommRing R] (τ : R →+* k)
    (Λ : Subgroup Rˣ)
    (hτ : ∀ x : Λ, ∀ n : ℕ, 0 < n → τ ((x : Rˣ) : R) ^ n = 1 → x ∈ CommGroup.torsion Λ) :
    IsHeightComparable τ Λ := by
  intro b φ hφ
  obtain ⟨r, v, xs, hv, hφprod, hdec⟩ := exists_linearIndependent_decomposition φ
  let T : Λ →* kˣ := (Units.map τ.toMonoidHom).comp Λ.subtype
  have hT : ∀ x : Λ, ((T x : kˣ) : k) = τ ((x : Rˣ) : R) := fun _ => rfl
  let γ : Fin r → kˣ := fun i => T (xs i)
  have hTprod : ∀ e : Fin r → ℤ, T (∏ i, xs i ^ e i) = ∏ i, γ i ^ e i :=
    fun e => by simp [γ, map_prod, map_zpow]
  have hγ : ∀ e : Fin r → ℤ, ∀ m : ℕ, 0 < m → (∏ i, γ i ^ e i) ^ m = 1 → e = 0 := by
    intro e m hm h
    have h1 : τ (((∏ i, xs i ^ e i : Λ) : Rˣ) : R) ^ m = 1 := by
      rw [← hT, hTprod, ← Units.val_pow_eq_pow_val, h, Units.val_one]
    have h2 := hτ _ m hm h1
    rw [← hφ, MonoidHom.mem_ker] at h2
    have h3 := hφprod e
    rw [h2, toAdd_one] at h3
    exact funext ((Fintype.linearIndependent_iff.mp hv) e h3.symm)
  obtain ⟨c, hc, hcγ⟩ := exists_pos_mul_sum_abs_le_logHeight₁_prod_zpow γ hγ
  obtain ⟨D, hD, hDe⟩ := exists_sum_abs_le_mul_sum_abs_sum_smul v hv
  set H : ℝ := ∑ i, logHeight₁ (γ i : k)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  set M : ℤ := ∑ i, ∑ j, |v i j|
  have hM : 0 ≤ M := by positivity
  refine ⟨H * D + M / c + 1, by positivity, fun x => ?_⟩
  obtain ⟨e, he, hy⟩ := hdec x
  rw [hφ] at hy
  obtain ⟨n, hn, hyn⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  have hζ : logHeight₁ ((T (x * (∏ i, xs i ^ e i)⁻¹) : kˣ) : k) = 0 := by
    refine logHeight₁_eq_zero_of_pow_eq_one hn ?_
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hyn, map_one, Units.val_one]
  have hτx : logHeight₁ (τ ((x : Rˣ) : R)) = logHeight₁ ((∏ i, γ i ^ e i : kˣ) : k) := by
    rw [← hT, ← logHeight₁_units_mul_of_logHeight₁_eq_zero hζ ((∏ i, γ i ^ e i : kˣ) : k),
      ← Units.val_mul, ← hTprod, ← map_mul, inv_mul_cancel_right]
  have hS : ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| =
      ((∑ j, |(∑ i, e i • v i) j| : ℤ) : ℝ) := by
    rw [he]; push_cast; rfl
  have hE : ∑ i, |(e i : ℝ)| = ((∑ i, |e i| : ℤ) : ℝ) := by push_cast; rfl
  rw [hS, hτx]
  refine le_mul_and_le_mul_of_le_mul (E := ((∑ i, |e i| : ℤ) : ℝ)) hc hH (by exact_mod_cast hD)
    (by exact_mod_cast hM) (zero_le_logHeight₁ _) (by positivity) ?_ (by exact_mod_cast hDe e)
    (by exact_mod_cast sum_abs_sum_smul_le v e) ?_
  · rw [← hE]; exact logHeight₁_prod_zpow_le γ e
  · rw [← hE]; exact hcγ e

/-- **Lemma 3.1 for a number-field centre**: over a number field `K` the inclusion of a
subalgebra into its (number) field is a height-comparing specialization. -/
theorem hasHeightSpecializations_of_numberField' (K : Type) [Field K] [NumberField K] :
    HasHeightSpecializations K := by
  intro E _ _ _ _ R _ Λ _
  have : FiniteDimensional ℚ E := Module.Finite.trans K E
  have : NumberField E := ⟨⟩
  refine ⟨E, inferInstance, inferInstance, (R.val : R →+* E), ?_⟩
  refine isHeightComparable_of_pow_eq_one' _ Λ fun x n hn h => ?_
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨n, hn, ?_⟩
  apply Subtype.val_injective
  apply Units.val_injective
  apply Subtype.val_injective
  simpa using h

end BlockCountsUnitEquation.HeightsComparable
