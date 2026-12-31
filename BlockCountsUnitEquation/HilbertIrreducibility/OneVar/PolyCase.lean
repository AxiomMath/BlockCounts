/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# The polynomial case

A monic `G ∈ ℚ[X][Y]` of intermediate degree cannot divide `p(t₀ + u, Y)` for all `u` in a ball
when `p` is monic irreducible: the remainder of `p(t₀ + X, Y)` mod `G` vanishes on the ball, hence
is zero, and `p` would factor.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- Evaluating the coefficients of `taylor (-t₀) f` at `t₀ + u` is evaluating those of `f` at
`u`. -/
theorem polyCase_comp_taylor (t0 : ℚ) (u : ℂ) :
    ((evalRingHom ((t0 : ℂ) + u)).comp (mapRingHom (algebraMap ℚ ℂ))).comp
        (taylorAlgHom (-t0) : ℚ[X] →ₐ[ℚ] ℚ[X]).toRingHom =
      (evalRingHom u).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp [taylor_X]

/-- A rational polynomial vanishing on a complex ball around `t₀` is zero. -/
theorem polyCase_eq_zero_of_eval (f : ℚ[X]) (t0 : ℚ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ u ∈ Metric.ball (0 : ℂ) ρ, (f.map (algebraMap ℚ ℂ)).eval ((t0 : ℂ) + u) = 0) :
    f = 0 := by
  have hinf : Set.Infinite {x | IsRoot (f.map (algebraMap ℚ ℂ)) x} := by
    let s : ℕ → ℂ := fun n => (t0 : ℂ) + ((ρ / (n + 2) : ℝ) : ℂ)
    have hs : Function.Injective s := by
      intro m n hmn
      simp only [s, add_right_inj, Complex.ofReal_inj] at hmn
      have : (m : ℝ) + 2 = n + 2 := by
        have h1 : (0:ℝ) < m + 2 := by positivity
        have h2 : (0:ℝ) < n + 2 := by positivity
        field_simp at hmn
        nlinarith
      exact_mod_cast (by linarith : (m : ℝ) = n)
    apply Set.infinite_of_injective_forall_mem hs
    intro n
    simp only [Set.mem_ofPred_eq, IsRoot.def, s]
    apply h
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  have := eq_zero_of_infinite_isRoot _ hinf
  exact (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).1 this

/-- If `p ∈ ℚ[X][Y]` is monic and irreducible, no monic `G ∈ ℚ[X][Y]` with `0 < deg_Y G < deg_Y p`
has `G(u, Y)` dividing `p(t₀ + u, Y)` in `ℂ[Y]` for every `u` in the complex ball of radius
`ρ > 0` about `0`. -/
theorem false_of_dvd_on_ball (p : ℚ[X][X]) (hm : p.Monic) (hirr : Irreducible p) (t0 : ℚ)
    (G : ℚ[X][X]) (hG : G.Monic) (hG0 : 0 < G.natDegree) (hGp : G.natDegree < p.natDegree)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hdvd : ∀ u ∈ Metric.ball (0 : ℂ) ρ,
      (G.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom u) ∣
        (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t0 : ℂ) + u))) :
    False := by
  set T : ℚ[X] →+* ℚ[X] := (taylorAlgHom (-t0) : ℚ[X] →ₐ[ℚ] ℚ[X]).toRingHom with hT
  have hTinj : Function.Injective T := (taylorEquiv (-t0)).injective
  set G' := G.map T with hG'
  have hG'm : G'.Monic := hG.map T
  have hG'deg : G'.natDegree = G.natDegree := natDegree_map_eq_of_injective hTinj G
  set φ : ℂ → ℚ[X] →+* ℂ := fun v => (evalRingHom v).comp (mapRingHom (algebraMap ℚ ℂ)) with hφ
  have hr : p %ₘ G' = 0 := by
    refine Polynomial.ext fun j => ?_
    rw [coeff_zero]
    apply polyCase_eq_zero_of_eval _ t0 ρ hρ
    intro u hu
    have key : (p %ₘ G').map (φ ((t0 : ℂ) + u)) = 0 := by
      rw [map_modByMonic _ hG'm, modByMonic_eq_zero_iff_dvd (hG'm.map _)]
      have e1 : G'.map (φ ((t0 : ℂ) + u)) =
          (G.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom u) := by
        rw [hG', map_map, map_map, polyCase_comp_taylor]
      have e2 : p.map (φ ((t0 : ℂ) + u)) =
          (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t0 : ℂ) + u)) := by
        rw [map_map]
      rw [e1, e2]; exact hdvd u hu
    have := congrArg (fun f => f.coeff j) key
    simpa [coeff_map, φ, eval_map_algebraMap, aeval_def] using this
  obtain ⟨q, hq⟩ := (modByMonic_eq_zero_iff_dvd hG'm).1 hr
  have hqm : q.Monic := hG'm.of_mul_monic_left (hq ▸ hm)
  have hdeg : p.natDegree = G'.natDegree + q.natDegree := by
    rw [hq, hG'm.natDegree_mul hqm]
  rcases hirr.isUnit_or_isUnit hq with h | h
  · rw [hG'm.isUnit_iff] at h
    rw [h, natDegree_one] at hG'deg; omega
  · rw [hqm.isUnit_iff] at h
    rw [h, natDegree_one] at hdeg; omega

end BlockCountsUnitEquation.HIT
