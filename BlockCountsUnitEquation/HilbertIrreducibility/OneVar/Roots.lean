/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Holomorphic roots near a separable fibre

If `F ∈ ℂ[u][Y]` is monic in `Y` and `F(0, Y)` is separable, its roots are holomorphic functions
of `u` near `0`: `F(u, Y) = ∏ᵢ (Y - yᵢ(u))`.

## Main results

* `exists_root_branch`: A simple root of `F(0, Y)` extends to a holomorphic root of `F(u, Y)`
  for `u` near `0`.
* `exists_analytic_roots`: If `F` is monic and `F(0, Y)` is separable, then near `0` the
  polynomial `F(u, Y)` factors as `∏ᵢ (Y - yᵢ(u))` with each `yᵢ` holomorphic.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- `F(u, y)` expanded as a finite sum of monomials in `y` with polynomial coefficients in `u`. -/
lemma roots_eval_map_eq_sum (F : ℂ[X][X]) (u y : ℂ) :
    (F.map (evalRingHom u)).eval y =
      ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).eval u * y ^ i := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
  simp [coeff_map]

/-- The evaluation `(u, y) ↦ F(u, y)` is smooth on `ℂ × ℂ`. -/
lemma roots_contDiff_eval (F : ℂ[X][X]) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun p : ℂ × ℂ => (F.map (evalRingHom p.1)).eval p.2) := by
  simp_rw [roots_eval_map_eq_sum]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have := (Polynomial.contDiff_aeval (𝕜 := ℂ) (F.coeff i) n).comp (contDiff_fst (E := ℂ) (F := ℂ))
  simpa [Function.comp_def, coe_aeval_eq_eval] using this

/-- The partial derivative in `y` of `(u, y) ↦ F(u, y)` at `(0, y0)`. -/
lemma roots_fderiv_comp_inr (F : ℂ[X][X]) (y0 : ℂ) :
    fderiv ℂ (fun p : ℂ × ℂ => (F.map (evalRingHom p.1)).eval p.2) (0, y0) ∘L
        ContinuousLinearMap.inr ℂ ℂ ℂ =
      (1 : ℂ →L[ℂ] ℂ).smulRight ((F.map (evalRingHom 0)).derivative.eval y0) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => (F.map (evalRingHom p.1)).eval p.2)
      (fderiv ℂ (fun p : ℂ × ℂ => (F.map (evalRingHom p.1)).eval p.2) (0, y0)) (0, y0) :=
    ((roots_contDiff_eval F 1).differentiable one_ne_zero _).hasFDerivAt
  have h2 := h1.comp y0 (hasFDerivAt_prodMk_right (0 : ℂ) y0)
  have h3 := ((F.map (evalRingHom 0)).hasDerivAt y0).hasFDerivAt
  exact h2.unique h3

/-- If `y0` is a simple root of `F(0, Y)`, then there is a holomorphic function `y` on a ball
around `0` with `y 0 = y0` and `F(u, y u) = 0` for every `u` in the ball. -/
theorem exists_root_branch (F : ℂ[X][X]) (y0 : ℂ)
    (hroot : (F.map (evalRingHom 0)).eval y0 = 0)
    (hsimple : (F.map (evalRingHom 0)).derivative.eval y0 ≠ 0) :
    ∃ ε > 0, ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (Metric.ball 0 ε) ∧ y 0 = y0 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ε, (F.map (evalRingHom u)).eval (y u) = 0 := by
  set f : ℂ × ℂ → ℂ := fun p => (F.map (evalRingHom p.1)).eval p.2 with hf
  have cdf : ContDiffAt ℂ 1 f (0, y0) := (roots_contDiff_eval F 1).contDiffAt
  have hinv : (fderiv ℂ f (0, y0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hf, roots_fderiv_comp_inr]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hsimple), ?_⟩
    ext
    simp [ContinuousLinearEquiv.unitsEquivAut_apply]
  set ψ := cdf.implicitFunction one_ne_zero hinv
  have h0 : ψ 0 = y0 := cdf.implicitFunction_apply_self one_ne_zero hinv
  have hev := cdf.eventually_apply_implicitFunction one_ne_zero hinv
  have hcd := (cdf.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and hcd)
  refine ⟨ε, hε, ψ, fun u hu => ?_, h0, fun u hu => ?_⟩
  · exact ((hball u hu).2.differentiableAt one_ne_zero).differentiableWithinAt
  · have := (hball u hu).1
    simpa [hf, hroot] using this

/-- If `F ∈ ℂ[u][Y]` is monic and `F(0, Y)` is separable, then on some ball around `0` there are
`natDegree F` holomorphic functions `yᵢ` with `F(u, Y) = ∏ᵢ (Y - yᵢ(u))`. -/
theorem exists_analytic_roots (F : ℂ[X][X]) (hm : F.Monic)
    (hsep : (F.map (evalRingHom 0)).Separable) :
    ∃ ρ > 0, ∃ y : Fin F.natDegree → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (y i) (Metric.ball 0 ρ)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ, F.map (evalRingHom u) = ∏ i, (X - C (y i u)) := by
  classical
  set p0 := F.map (evalRingHom 0)
  have hdeg : ∀ u : ℂ, (F.map (evalRingHom u)).natDegree = F.natDegree :=
    fun u => hm.natDegree_map _
  have hmon : ∀ u : ℂ, (F.map (evalRingHom u)).Monic := fun u => hm.map _
  have hnd : p0.roots.Nodup := nodup_roots hsep
  have hcard : p0.roots.toFinset.card = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hdeg 0]
  set e := p0.roots.toFinset.equivFinOfCardEq hcard
  set r : Fin F.natDegree → ℂ := fun i => (e.symm i).1
  have hrinj : Function.Injective r := fun i j h =>
    e.symm.injective (Subtype.ext h)
  have hroot : ∀ i, p0.eval (r i) = 0 := fun i =>
    (mem_roots (hmon 0).ne_zero).1 (Multiset.mem_toFinset.1 (e.symm i).2)
  have hsimple : ∀ i, p0.derivative.eval (r i) ≠ 0 := fun i => by
    have := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := r i) (by simpa using hroot i)
    simpa using this
  choose ε hε y hy using fun i => exists_root_branch F (r i) (hroot i) (hsimple i)
  have h1 : ∀ᶠ u in nhds (0 : ℂ), ∀ i, u ∈ Metric.ball (0 : ℂ) (ε i) :=
    Filter.eventually_all.2 fun i => Metric.ball_mem_nhds 0 (hε i)
  have hc : ∀ i, ContinuousAt (y i) 0 := fun i =>
    ((hy i).1.differentiableAt (Metric.ball_mem_nhds 0 (hε i))).continuousAt
  have h2 : ∀ᶠ u in nhds (0 : ℂ), ∀ i j, i ≠ j → y i u ≠ y j u :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun u h => absurd hij h
      have hne : y i 0 - y j 0 ≠ 0 := by
        rw [(hy i).2.1, (hy j).2.1]
        exact sub_ne_zero.2 fun h => hij (hrinj h)
      filter_upwards [((hc i).sub (hc j)).eventually_ne hne] with u hu _
      exact sub_ne_zero.1 hu
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h2)
  refine ⟨ρ, hρ, y, fun i => (hy i).1.mono fun u hu => (hball u hu).1 i, fun u hu => ?_⟩
  have hinj : Function.Injective fun i => y i u := fun i j h => by
    by_contra hij
    exact (hball u hu).2 i j hij h
  have hM : (Finset.univ.val.map fun i => y i u).Nodup :=
    Multiset.Nodup.map hinj Finset.univ.nodup
  have hsub : (Finset.univ.val.map fun i => y i u) ≤ (F.map (evalRingHom u)).roots :=
    (Multiset.le_iff_subset hM).2 fun a ha => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (mem_roots (hmon u).ne_zero).2 ((hy i).2.2 u ((hball u hu).1 i))
  have hle : (F.map (evalRingHom u)).roots.card ≤ (Finset.univ.val.map fun i => y i u).card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hdeg u]
    exact card_roots' _
  have heq := Multiset.eq_of_le_of_card_le hsub hle
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hmon u)
    (by rw [← heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hdeg u])
  rw [← hprod, ← heq, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end BlockCountsUnitEquation.HIT
