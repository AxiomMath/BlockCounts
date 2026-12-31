/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Derivatives of `x ↦ Re (x^m h(1/x))` at infinity

If `h(u) = Σ aₗ uˡ` near `0` and `Re aₗ ≠ 0` for some `l > m`, then the `(m+1)`-st derivative
of `ψ(x) = Re (x^m h(1/x))` is eventually nonzero and `O(x^{-(m+2)})`.

## Main results

* `BlockCountsUnitEquation.HIT.asymp_iteratedDeriv_pow_mul_inv`: for `f` holomorphic,
  `D^{n+1} [z^n f(1/z)] = (-1)^{n+1} z^{-(n+2)} f^{(n+1)}(1/z)`.
* `BlockCountsUnitEquation.HIT.iteratedDeriv_re_inv_asymp`: the asymptotic statement above.

## Implementation notes

By the identity above, for real `t` large,
`ψ^{(m+1)}(t) = (-1)^{m+1} t^{-(m+2)} g(1/t)` where `g(s) = Re h^{(m+1)}(s)` is real-analytic
at `0`. The function `g` is not identically zero near `0`, since its derivative of order
`l - m - 1` at `0` is `l! Re aₗ ≠ 0`; by the isolated zeros principle it is nonzero on a
punctured neighbourhood of `0`, and it is bounded near `0`. Real derivatives of `x ↦ Re F(x)`
are the real parts of the complex derivatives of `F`.
-/

@[expose] public section

open Filter Topology

namespace BlockCountsUnitEquation.HIT

/-- If `h` has the power series `pS` on a ball about `0`, then `h^{(l)}(0) = l! * pS.coeff l`. -/
theorem asymp_iteratedDeriv_coeff {h : ℂ → ℂ} {pS : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ENNReal} (hh : HasFPowerSeriesOnBall h pS 0 ρ) (l : ℕ) :
    iteratedDeriv l h 0 = (l.factorial : ℂ) * pS.coeff l := by
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hh.factorial_smul (y := 1) l]
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp [nsmul_eq_mul]

/-- Real derivatives of `x ↦ Re (F x)` along the real line. -/
theorem asymp_iteratedDeriv_re {F : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hF : AnalyticOnNhd ℂ F W) (k : ℕ) :
    ∀ x : ℝ, (x : ℂ) ∈ W →
      iteratedDeriv k (fun y : ℝ => (F y).re) x = (iteratedDeriv k F x).re := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hS : IsOpen {y : ℝ | (y : ℂ) ∈ W} := hW.preimage Complex.continuous_ofReal
    have hev : iteratedDeriv k (fun y : ℝ => (F y).re) =ᶠ[𝓝 x]
        fun y : ℝ => (iteratedDeriv k F y).re := by
      filter_upwards [hS.mem_nhds hx] with y hy using ih y hy
    have hd : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F x) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      have hA : AnalyticOnNhd ℂ (iteratedDeriv k F) W := by
        rw [iteratedDeriv_eq_iterate]; exact hF.iterated_deriv k
      exact (hA _ hx).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ]
    exact (hd.real_of_complex.congr_of_eventuallyEq hev).deriv

/-- For `F` analytic on an open set `W` and real `x` with `x ∈ W`, the `k`-th derivative of
`y ↦ Re (F y)` on `ℝ` has derivative at `x` equal to its `(k+1)`-st derivative at `x`. -/
theorem asymp_hasDerivAt_re {F : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hF : AnalyticOnNhd ℂ F W) (k : ℕ) (x : ℝ) (hx : (x : ℂ) ∈ W) :
    HasDerivAt (iteratedDeriv k (fun y : ℝ => (F y).re))
      (iteratedDeriv (k + 1) (fun y : ℝ => (F y).re) x) x := by
  have hS : IsOpen {y : ℝ | (y : ℂ) ∈ W} := hW.preimage Complex.continuous_ofReal
  have hev : iteratedDeriv k (fun y : ℝ => (F y).re) =ᶠ[𝓝 x]
      fun y : ℝ => (iteratedDeriv k F y).re := by
    filter_upwards [hS.mem_nhds hx] with y hy using asymp_iteratedDeriv_re hW hF k y hy
  have hd : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F x) (x : ℂ) := by
    rw [iteratedDeriv_succ]
    have hA : AnalyticOnNhd ℂ (iteratedDeriv k F) W := by
      rw [iteratedDeriv_eq_iterate]; exact hF.iterated_deriv k
    exact (hA _ hx).differentiableAt.hasDerivAt
  rw [asymp_iteratedDeriv_re hW hF (k + 1) x hx]
  exact hd.real_of_complex.congr_of_eventuallyEq hev

/-- `(w g)^{(k)} = w g^{(k)} + k g^{(k-1)}`. -/
theorem asymp_iteratedDeriv_id_mul {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w) (k : ℕ) :
    iteratedDeriv (k + 1) (fun y => y * g y) w =
      w * iteratedDeriv (k + 1) g w + (k + 1) * iteratedDeriv k g w := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [iteratedDeriv_fun_id]
  ring


/-- If `V` is open in `ℂ`, then so is `{z | z ≠ 0 ∧ z⁻¹ ∈ V}`. -/
theorem asymp_isOpen_inv_preimage {V : Set ℂ} (hV : IsOpen V) :
    IsOpen {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ V} := by
  have := (continuousOn_inv₀ (G₀ := ℂ)).isOpen_inter_preimage isOpen_ne hV
  convert this using 1
  ext z; simp

/-- For `z ≠ 0` and `f` differentiable at `z⁻¹`, the function `y ↦ f y⁻¹` has derivative
`f'(z⁻¹) * -(z ^ 2)⁻¹` at `z`. -/
theorem asymp_hasDerivAt_comp_inv {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hf : DifferentiableAt ℂ f z⁻¹) :
    HasDerivAt (fun y => f y⁻¹) (deriv f z⁻¹ * -(z ^ 2)⁻¹) z :=
  hf.hasDerivAt.comp z (hasDerivAt_inv hz)

/-- `D^{n+1} [z^n f(1/z)] = (-1)^{n+1} z^{-(n+2)} f^{(n+1)}(1/z)`. -/
theorem asymp_iteratedDeriv_pow_mul_inv {V : Set ℂ} (hV : IsOpen V) (n : ℕ) :
    ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f V → ∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ V →
      iteratedDeriv (n + 1) (fun y => y ^ n * f y⁻¹) z =
        (-1) ^ (n + 1) * (z ^ (n + 2))⁻¹ * iteratedDeriv (n + 1) f z⁻¹ := by
  induction n with
  | zero =>
    intro f hf z hz hzV
    simp only [pow_zero, one_mul, zero_add, iteratedDeriv_one]
    rw [(asymp_hasDerivAt_comp_inv hz (hf _ hzV).differentiableAt).deriv]
    ring
  | succ n ih =>
    intro f hf z hz hzV
    have hU := asymp_isOpen_inv_preimage hV
    set Tf : ℂ → ℂ := fun w => ((n : ℂ) + 1) * f w - w * deriv f w with hTf
    have hTfA : AnalyticOnNhd ℂ Tf V := by
      intro w hw
      have h1 := hf w hw
      have h2 := (hf w hw).deriv
      simp only [hTf]
      fun_prop
    have hderiv : deriv (fun y => y ^ (n + 1) * f y⁻¹) =ᶠ[𝓝 z] fun y => y ^ n * Tf y⁻¹ := by
      filter_upwards [hU.mem_nhds ⟨hz, hzV⟩] with y hy
      have := (hasDerivAt_pow (n + 1) y).mul
        (asymp_hasDerivAt_comp_inv hy.1 (hf _ hy.2).differentiableAt)
      rw [show (fun y => y ^ (n + 1) * f y⁻¹) = (fun x => x ^ (n + 1)) * (fun y => f y⁻¹)
        from rfl, this.deriv]
      simp only [hTf]
      have hy0 := hy.1
      field_simp
      push_cast
      ring
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, ih Tf hTfA z hz hzV]
    have hw := hf _ hzV
    have hT : iteratedDeriv (n + 1) Tf z⁻¹ = -(z⁻¹ * iteratedDeriv (n + 2) f z⁻¹) := by
      simp only [hTf]
      have c1 : ContDiffAt ℂ (n + 1 : ℕ) (fun w => ((n : ℂ) + 1) * f w) z⁻¹ :=
        (analyticAt_const.mul hw).contDiffAt
      have c2 : ContDiffAt ℂ (n + 1 : ℕ) (fun w => w * deriv f w) z⁻¹ :=
        (analyticAt_id.mul hw.deriv).contDiffAt
      rw [iteratedDeriv_fun_sub c1 c2,
        iteratedDeriv_const_mul_field, asymp_iteratedDeriv_id_mul hw.deriv,
        ← iteratedDeriv_succ', ← iteratedDeriv_succ']
      ring
    rw [hT]
    field_simp
    ring


/-- Let `h` have the power series `pS` on a ball about `0`, and let `m < l` with
`Re (pS.coeff l) ≠ 0`. For `ψ(x) = Re (x ^ m * h (1 / x))` on `ℝ`, there are `X0 > 0` and `C`
such that for all `t ≥ X0` the derivatives `ψ^{(k)}` with `k ≤ m` are differentiable at `t`,
`ψ^{(m+1)}(t) ≠ 0`, and `|ψ^{(m+1)}(t)| ≤ C / t ^ (m + 2)`. -/
theorem iteratedDeriv_re_inv_asymp {h : ℂ → ℂ} {pS : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ENNReal} (hh : HasFPowerSeriesOnBall h pS 0 ρ) (m l : ℕ) (hl : m < l)
    (hre : (pS.coeff l).re ≠ 0) :
    ∃ X0 C : ℝ, 0 < X0 ∧ ∀ t : ℝ, X0 ≤ t →
      (∀ k ≤ m, HasDerivAt (iteratedDeriv k (fun x : ℝ => ((x : ℂ) ^ m * h (1 / (x : ℂ))).re))
        (iteratedDeriv (k + 1) (fun x : ℝ => ((x : ℂ) ^ m * h (1 / (x : ℂ))).re) t) t) ∧
      iteratedDeriv (m + 1) (fun x : ℝ => ((x : ℂ) ^ m * h (1 / (x : ℂ))).re) t ≠ 0 ∧
      |iteratedDeriv (m + 1) (fun x : ℝ => ((x : ℂ) ^ m * h (1 / (x : ℂ))).re) t| ≤
        C / t ^ (m + 2) := by
  simp only [one_div]
  obtain ⟨r, hr0, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hh.r_pos
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  set V : Set ℂ := Metric.ball 0 r with hVdef
  have hV : IsOpen V := Metric.isOpen_ball
  have hA : AnalyticOnNhd ℂ h V := by
    intro w hw
    apply hh.analyticAt_of_mem
    have : ‖w‖ < r := by simpa [hVdef] using hw
    have h1 : (‖w‖₊ : ENNReal) < r := by exact_mod_cast this
    have h2 : ‖w‖ₑ < ρ := by rw [eNorm_eq_nnNorm]; exact h1.trans hrρ
    simpa [Metric.mem_eball, edist_zero_right] using h2
  set W : Set ℂ := {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ V} with hWdef
  have hW : IsOpen W := asymp_isOpen_inv_preimage hV
  have hη : AnalyticOnNhd ℂ (fun z : ℂ => z ^ m * h z⁻¹) W := by
    intro z hz
    exact (analyticAt_id.pow m).mul ((hA _ hz.2).comp (analyticAt_inv hz.1))
  set H : ℂ → ℂ := iteratedDeriv (m + 1) h with hHdef
  have hHA : AnalyticOnNhd ℂ H V := by
    rw [hHdef, iteratedDeriv_eq_iterate]; exact hA.iterated_deriv _
  set g : ℝ → ℝ := fun s => (H s).re with hgdef
  have h0V : ((0 : ℝ) : ℂ) ∈ V := by simp [hVdef, hr0']
  have hgA : AnalyticAt ℝ g 0 := by
    have h1 : AnalyticAt ℝ H ((0 : ℝ) : ℂ) := (hHA _ h0V).restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (h1.comp (Complex.ofRealCLM.analyticAt 0))
  have hgne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), g s ≠ 0 := by
    rcases hgA.eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · exfalso
      set j := l - (m + 1)
      have e1 : iteratedDeriv j g 0 = 0 := by
        rw [Filter.EventuallyEq.iteratedDeriv_eq j hz]; simp
      have e2 : iteratedDeriv j g 0 = (l.factorial : ℝ) * (pS.coeff l).re := by
        rw [hgdef, asymp_iteratedDeriv_re hV hHA j 0 h0V]
        have : iteratedDeriv j H = iteratedDeriv l h := by
          rw [hHdef, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← Function.iterate_add_apply, show j + (m + 1) = l by omega,
            ← iteratedDeriv_eq_iterate]
        rw [this, Complex.ofReal_zero, asymp_iteratedDeriv_coeff hh l]
        simp
      rw [e2] at e1
      exact hre ((mul_eq_zero.1 e1).resolve_left (by positivity))
    · exact hz
  obtain ⟨ε, hε, hεg⟩ : ∃ ε > 0, ∀ s : ℝ, 0 < s → s < ε → g s ≠ 0 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgne
    obtain ⟨ε, hε, hh'⟩ := hgne
    refine ⟨ε, hε, fun s hs hsε => hh' ?_ hs.ne'⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsε
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → |g s| ≤ |g 0| + 1 := by
    have hc := hgA.continuousAt
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc 1 one_pos
    refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
    have := hδ' (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsδ)
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (g s) (g 0)
    linarith
  refine ⟨1 / r + 1 / ε + 1 / δ + 1, |g 0| + 1, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hts : 0 < t⁻¹ := inv_pos.2 ht0
  have hlt : ∀ a : ℝ, 0 < a → 1 / a < t → t⁻¹ < a := by
    intro a ha hat
    rw [inv_lt_comm₀ ht0 ha]; simpa using hat
  have htr : t⁻¹ < r := hlt r hr0' (by
    have : 0 < 1 / ε := by positivity
    have : 0 < 1 / δ := by positivity
    linarith)
  have htε : t⁻¹ < ε := hlt ε hε (by
    have : 0 < 1 / (r : ℝ) := by positivity
    have : 0 < 1 / δ := by positivity
    linarith)
  have htδ : t⁻¹ < δ := hlt δ hδ (by
    have : 0 < 1 / (r : ℝ) := by positivity
    have : 0 < 1 / ε := by positivity
    linarith)
  have htW : ((t : ℝ) : ℂ) ∈ W := by
    refine ⟨by exact_mod_cast ht0.ne', ?_⟩
    simp only [hVdef, Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0]
    exact htr
  have key : iteratedDeriv (m + 1) (fun x : ℝ => ((x : ℂ) ^ m * h (x : ℂ)⁻¹).re) t =
      (-1) ^ (m + 1) * (t ^ (m + 2))⁻¹ * g t⁻¹ := by
    rw [asymp_iteratedDeriv_re hW hη (m + 1) t htW,
      asymp_iteratedDeriv_pow_mul_inv hV m h hA _ htW.1 htW.2]
    have : ((-1 : ℂ) ^ (m + 1) * ((t : ℂ) ^ (m + 2))⁻¹) =
        (((-1 : ℝ) ^ (m + 1) * (t ^ (m + 2))⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv t, Complex.re_ofReal_mul]
  refine ⟨fun k _ => asymp_hasDerivAt_re hW hη k t htW, ?_, ?_⟩
  · rw [key]
    have a1 := hεg _ hts htε
    have a2 : (t ^ (m + 2))⁻¹ ≠ 0 := by positivity
    have a3 : ((-1 : ℝ) ^ (m + 1)) ≠ 0 := by simp
    exact mul_ne_zero (mul_ne_zero a3 a2) a1
  · rw [key, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.2 (pow_pos ht0 (m + 2))), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hδg _ hts htδ) (inv_pos.2 (pow_pos ht0 (m + 2))).le

end BlockCountsUnitEquation.HIT
