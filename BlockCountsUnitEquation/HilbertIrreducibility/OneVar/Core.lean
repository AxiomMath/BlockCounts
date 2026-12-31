/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.Separable
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.Integrality
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.SubProduct
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.RationalPoly
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.PolyCase
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.Roots
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.NoAP

/-!
# The reducible specializations of one monic polynomial

For `p ∈ ℚ[X][Y]` monic irreducible of positive degree and `t₀` off finitely many values, the
`N` with `p(t₀ + 1/N, Y)` reducible are covered by finitely many sets `Q i` (one per proper subset
`S` of the roots: "the factor `∏_{i∈S}(Y - yᵢ(1/N))` is rational with integral scaled
coefficients"), none containing a long arithmetic progression with difference at most its start.

## Main results

* `BlockCountsUnitEquation.HIT.reducible_spec_covered`: the covering statement above.

## Implementation notes

For a proper subset `S` of the roots, the coefficients `h_{S,j}` of `∏_{i∈S}(Y - yᵢ(u))` are
holomorphic near `0`. If some power series coefficient of some `h_{S,j}` beyond `D (k - j)` is
nonzero, `core_noAP_of_coeff_ne_zero` rules out long progressions. Otherwise every `h_{S,j}` is a
polynomial, and rational values along a progression make `∏_{i∈S}(Y - yᵢ(u))` a rational factor
of `p(t₀ + u, Y)` on a ball (`core_false_of_coeff_eq_zero`), which is impossible.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- The coefficients of `∏ i ∈ S, (X - C (y i u))` are differentiable in `u` when the `y i` are. -/
theorem core_differentiableOn_coeff_prod {n : ℕ} (y : Fin n → ℂ → ℂ) (U : Set ℂ)
    (hy : ∀ i, DifferentiableOn ℂ (y i) U) (S : Finset (Fin n)) :
    ∀ j, DifferentiableOn ℂ (fun u => (∏ i ∈ S, (X - C (y i u))).coeff j) U := by
  induction S using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty]
    exact differentiableOn_const _
  | insert a S ha ih =>
    intro j
    simp_rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    cases j with
    | zero =>
      simp only [mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub]
      exact ((hy a).mul (ih 0)).neg
    | succ j =>
      simp only [coeff_X_mul]
      exact (ih j).sub ((hy a).mul (ih (j + 1)))

/-- If a power series coefficient beyond `D * e` is nonzero, the scaled values
`(c N ^ D) ^ e h (1 / N)` are not integers along any long progression. -/
theorem core_noAP_of_coeff_ne_zero {h : ℂ → ℂ} {pS : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ENNReal} (hh : HasFPowerSeriesOnBall h pS 0 R) (c D e l : ℕ) (hc : 0 < c)
    (hl : D * e < l) (ha : pS.coeff l ≠ 0) :
    ∃ L X0 : ℕ, ∀ x r : ℕ, 0 < r → r ≤ x → X0 ≤ x → ¬ ∀ j < L, ∃ z : ℤ,
      ((c : ℂ) * ((x + j * r : ℕ) : ℂ) ^ D) ^ e * h (1 / ((x + j * r : ℕ) : ℂ)) = z := by
  obtain ⟨μ, hμa, hμz⟩ : ∃ μ : ℂ, (μ * pS.coeff l).re ≠ 0 ∧
      ∀ z : ℤ, ∃ z' : ℤ, (μ * z).re = z' := by
    by_cases h0 : (pS.coeff l).re ≠ 0
    · exact ⟨1, by simpa using h0, fun z => ⟨z, by simp⟩⟩
    · refine ⟨-Complex.I, ?_, fun z => ⟨0, by simp⟩⟩
      refine fun him => ha (Complex.ext ?_ ?_)
      · simpa using h0
      · simpa [Complex.mul_re] using him
  have hre : (((μ * (c : ℂ) ^ e) • pS).coeff l).re ≠ 0 := by
    change (μ * (c : ℂ) ^ e * pS.coeff l).re ≠ 0
    rw [show μ * (c : ℂ) ^ e * pS.coeff l = (((c : ℝ) ^ e : ℝ) : ℂ) * (μ * pS.coeff l) by
      push_cast; ring]
    rw [Complex.re_ofReal_mul]
    exact mul_ne_zero (by positivity) hμa
  obtain ⟨L, X0, H⟩ := noAP_of_coeff_re_ne_zero (hh.const_smul (c := μ * (c : ℂ) ^ e))
    (D * e) l hl hre
  refine ⟨L, X0, fun x r hr hrx hx hall => H x r hr hrx hx fun j hj => ?_⟩
  obtain ⟨z, hz⟩ := hall j hj
  have hval : (((x + j * r : ℕ) : ℂ)) ^ (D * e) *
      ((μ * (c : ℂ) ^ e) • h) (1 / ((x + j * r : ℕ) : ℂ)) = μ * z := by
    rw [Pi.smul_apply, smul_eq_mul, ← hz]; ring
  rw [hval]
  exact hμz z

/-- A function whose power series at `0` vanishes beyond degree `n` agrees on the ball with a
polynomial of degree at most `n`. -/
theorem core_exists_poly_of_coeff_eq_zero {h : ℂ → ℂ} {pS : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : NNReal} (hh : HasFPowerSeriesOnBall h pS 0 ρ) (n : ℕ)
    (hz : ∀ l, n < l → pS.coeff l = 0) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ u ∈ Metric.ball (0 : ℂ) ρ, h u = P.eval u := by
  refine ⟨∑ l ∈ Finset.range (n + 1), C (pS.coeff l) * X ^ l,
    natDegree_sum_le_of_forall_le _ _ fun l hl => (natDegree_C_mul_X_pow_le _ _).trans ?_,
    fun u hu => ?_⟩
  · simp only [Finset.mem_range] at hl
    omega
  · rw [eq_sum_of_coeff_eq_zero hh n hz u (by rwa [Metric.eball_coe])]
    simp [eval_finsetSum]

/-- `X ^ k + ∑ j < k, C (a j) * X ^ j` is monic of degree `k`. -/
theorem core_monic_X_pow_add_sum {R : Type*} [Semiring R] [Nontrivial R] (k : ℕ) (a : ℕ → R) :
    (X ^ k + ∑ j ∈ Finset.range k, C (a j) * X ^ j).Monic ∧
      (X ^ k + ∑ j ∈ Finset.range k, C (a j) * X ^ j).natDegree = k := by
  have hlt : (∑ j ∈ Finset.range k, C (a j) * X ^ j).degree < (k : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hmk
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun j hj => by grind
  exact ⟨monic_X_pow_add hlt,
    by rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]⟩

/-- If every coefficient of `u ↦ B u` is a polynomial of degree `≤ D * (k - j)` on a ball
(its power series terminates), then the scaled values cannot all be integers along a long
progression: otherwise `B` is a rational factor of `p(t₀ + u, Y)` on the ball. -/
theorem core_false_of_coeff_eq_zero (p : ℚ[X][X]) (hm : p.Monic) (hirr : Irreducible p)
    (t0 : ℚ) (B : ℂ → ℂ[X]) (k : ℕ) (hk0 : 0 < k) (hkn : k < p.natDegree)
    (hBm : ∀ u, (B u).Monic) (hBdeg : ∀ u, (B u).natDegree = k) (ρ : NNReal) (hρ : 0 < ρ)
    (hBdvd : ∀ u ∈ Metric.ball (0 : ℂ) ρ,
      B u ∣ (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t0 : ℂ) + u)))
    (pS : ℕ → FormalMultilinearSeries ℂ ℂ ℂ)
    (hpS : ∀ j, HasFPowerSeriesOnBall (fun u => (B u).coeff j) (pS j) 0 ρ)
    (c D : ℕ) (hc : 0 < c) (hz : ∀ j ≤ k, ∀ l, D * (k - j) < l → (pS j).coeff l = 0) :
    ∃ L : ℕ, ∀ x r : ℕ, 0 < r → ¬ ∀ i < L, (0 < x + i * r ∧
      1 / ((x + i * r : ℕ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ ∧ ∀ j ≤ k, ∃ z : ℤ,
        ((c : ℂ) * ((x + i * r : ℕ) : ℂ) ^ D) ^ (k - j) *
          (B (1 / ((x + i * r : ℕ) : ℂ))).coeff j = z) := by
  refine ⟨D * k + 1, fun x r hr H => ?_⟩
  set pts : Finset ℚ := (Finset.range (D * k + 1)).image (fun i => 1 / ((x + i * r : ℕ) : ℚ))
  have hcard : pts.card = D * k + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simp only [one_div, inv_inj, Nat.cast_inj] at hab
    exact Nat.eq_of_mul_eq_mul_right hr (by omega)
  have hP : ∀ j, ∃ P' : ℚ[X], j < k → ∀ u ∈ Metric.ball (0 : ℂ) ρ,
      (B u).coeff j = (P'.map (algebraMap ℚ ℂ)).eval u := by
    intro j
    by_cases hj : j < k
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    obtain ⟨P, hP, hPe⟩ := core_exists_poly_of_coeff_eq_zero (hpS j) _ (hz j hj.le)
    have hPdeg : P.natDegree < pts.card := by
      rw [hcard]
      exact Nat.lt_succ_of_le (hP.trans (Nat.mul_le_mul_left D (Nat.sub_le k j)))
    obtain ⟨P', hP'⟩ := exists_rat_poly_of_eval_rat P pts hPdeg (by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hN, hNb, hNz⟩ := H i (by simpa using hi)
      obtain ⟨z, hz⟩ := hNz j hj.le
      refine ⟨z / ((c : ℚ) * ((x + i * r : ℕ) : ℚ) ^ D) ^ (k - j), ?_⟩
      have hcast : (((1 / ((x + i * r : ℕ) : ℚ)) : ℚ) : ℂ) = 1 / ((x + i * r : ℕ) : ℂ) := by
        push_cast; rfl
      rw [hcast, ← hPe _ hNb]
      have hne : ((c : ℂ) * ((x + i * r : ℕ) : ℂ) ^ D) ^ (k - j) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hc.ne')
          (pow_ne_zero _ (by exact_mod_cast hN.ne')))
      push_cast at hz hne ⊢
      rw [eq_div_iff hne, mul_comm, hz])
    exact ⟨P', fun _ u hu => (hPe u hu).trans (by rw [hP'])⟩
  choose P' hP' using hP
  obtain ⟨hGm, hGdeg⟩ := core_monic_X_pow_add_sum k P'
  set G : ℚ[X][X] := X ^ k + ∑ j ∈ Finset.range k, C (P' j) * X ^ j with hGdef
  refine false_of_dvd_on_ball p hm hirr t0 G hGm (by omega) (by omega) ρ (by exact_mod_cast hρ)
    fun u hu => ?_
  convert hBdvd u hu using 1
  have hk1 : (B u).coeff k = 1 := by
    rw [← hBdeg u]
    exact (hBm u).coeff_natDegree
  conv_rhs => rw [as_sum_range_C_mul_X_pow (B u), hBdeg u, Finset.sum_range_succ, hk1, map_one,
    one_mul]
  simp only [hGdef, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, coe_evalRingHom, eval_map]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hP' j (Finset.mem_range.mp hj) u hu, eval_map]

/-- Specializing `X ↦ q` and then mapping to `ℂ` is mapping to `ℂ` and then specializing. -/
theorem core_map_map_evalRingHom (p : ℚ[X][X]) (q : ℚ) :
    (p.map (evalRingHom q)).map (algebraMap ℚ ℂ) =
      (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom (q : ℂ)) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a <;> simp

/-- Shifting the inner variable by `t` and then specializing at `u` is specializing at `t + u`. -/
theorem core_map_compRingHom_evalRingHom (P : ℂ[X][X]) (t u : ℂ) :
    (P.map (compRingHom (X + C t))).map (evalRingHom u) = P.map (evalRingHom (t + u)) := by
  rw [Polynomial.map_map]
  congr 1
  ext a <;> simp [add_comm]

/-- A monic polynomial over a field of positive degree that is not irreducible has a monic
factor of intermediate degree. -/
theorem core_exists_monic_factor {K : Type*} [Field K] (f : K[X]) (hf : f.Monic)
    (h0 : 0 < f.natDegree) (hirr : ¬ Irreducible f) :
    ∃ A : K[X], A.Monic ∧ A ∣ f ∧ 0 < A.natDegree ∧ A.natDegree < f.natDegree := by
  rw [hf.irreducible_iff_natDegree] at hirr
  push Not at hirr
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at h0
  obtain ⟨A, B, hA, hB, hAB, hA0, hB0⟩ := hirr hf1
  have hdeg := hA.natDegree_mul hB
  rw [hAB] at hdeg
  exact ⟨A, hA, ⟨B, hAB.symm⟩, Nat.pos_of_ne_zero hA0, by omega⟩

/-- A monic family `B u` of intermediate degree `k` dividing `p(t₀ + u, Y)` on a ball has scaled
coefficients `(c N ^ D) ^ (k - j) (B (1 / N)).coeff j` that are not all integers along any long
progression. -/
theorem core_noAP_of_dvd (p : ℚ[X][X]) (hm : p.Monic) (hirr : Irreducible p)
    (t0 : ℚ) (B : ℂ → ℂ[X]) (k : ℕ) (hk0 : 0 < k) (hkn : k < p.natDegree)
    (hBm : ∀ u, (B u).Monic) (hBdeg : ∀ u, (B u).natDegree = k) (ρ : NNReal) (hρ : 0 < ρ)
    (hBdvd : ∀ u ∈ Metric.ball (0 : ℂ) ρ,
      B u ∣ (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t0 : ℂ) + u)))
    (pS : ℕ → FormalMultilinearSeries ℂ ℂ ℂ)
    (hpS : ∀ j, HasFPowerSeriesOnBall (fun u => (B u).coeff j) (pS j) 0 ρ)
    (c D : ℕ) (hc : 0 < c) :
    ∃ L X0 : ℕ, ∀ x r : ℕ, 0 < r → r ≤ x → X0 ≤ x → ¬ ∀ i < L, (0 < x + i * r ∧
      1 / ((x + i * r : ℕ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ ∧ ∀ j ≤ k, ∃ z : ℤ,
        ((c : ℂ) * ((x + i * r : ℕ) : ℂ) ^ D) ^ (k - j) *
          (B (1 / ((x + i * r : ℕ) : ℂ))).coeff j = z) := by
  by_cases hA : ∃ j ≤ k, ∃ l, D * (k - j) < l ∧ (pS j).coeff l ≠ 0
  · obtain ⟨j, hj, l, hl, ha⟩ := hA
    obtain ⟨L, X0, H⟩ := core_noAP_of_coeff_ne_zero (hpS j) c D (k - j) l hc hl ha
    exact ⟨L, X0, fun x r hr hrx hx hall => H x r hr hrx hx fun i hi => (hall i hi).2.2 j hj⟩
  · push Not at hA
    obtain ⟨L, H⟩ := core_false_of_coeff_eq_zero p hm hirr t0 B k hk0 hkn hBm hBdeg ρ hρ hBdvd
      pS hpS c D hc fun j hj l hl => hA j hj l hl
    exact ⟨L, 0, fun x r hr _ _ => H x r hr⟩

/-- If `2 / ρ < N₁ ≤ N`, then `N` is positive and `1 / N` lies in the ball of radius `ρ / 2`. -/
theorem core_one_div_mem_ball {ρ : ℝ} (hρ : 0 < ρ) {N1 N : ℕ} (hN1 : 2 / ρ < N1)
    (hN : N1 ≤ N) : 0 < N ∧ 1 / (N : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
  have hNr : (N1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := (lt_trans (by positivity) hN1).trans_le hNr
  refine ⟨by exact_mod_cast hNpos, ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, Complex.norm_natCast,
    div_lt_iff₀ hNpos]
  rw [div_lt_iff₀ hρ] at hN1
  nlinarith

/-- If `p(t₀, Y)` is separable, then near `u = 0` the polynomial `p(t₀ + u, Y)` factors as
`∏ i, (Y - yᵢ(u))` with `deg p` holomorphic roots `yᵢ`. -/
theorem core_exists_analytic_roots_shift (p : ℚ[X][X]) (hm : p.Monic) (t0 : ℚ)
    (hsep : (p.map (evalRingHom t0)).Separable) :
    ∃ n : ℕ, n = p.natDegree ∧ ∃ ρ > 0, ∃ y : Fin n → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (y i) (Metric.ball 0 ρ)) ∧ ∀ u ∈ Metric.ball (0 : ℂ) ρ,
        (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t0 : ℂ) + u)) =
          ∏ i, (X - C (y i u)) := by
  set P : ℂ[X][X] := p.map (mapRingHom (algebraMap ℚ ℂ)) with hPdef
  set F : ℂ[X][X] := P.map (compRingHom (X + C (t0 : ℂ))) with hFdef
  have hPm : P.Monic := hm.map _
  have hFsep : (F.map (evalRingHom 0)).Separable := by
    rw [hFdef, core_map_compRingHom_evalRingHom, add_zero, hPdef, ← core_map_map_evalRingHom]
    exact hsep.map
  obtain ⟨ρ, hρ, y, hy, hprod⟩ := exists_analytic_roots F (hPm.map _) hFsep
  refine ⟨F.natDegree, by rw [hFdef, hPm.natDegree_map, hPdef, hm.natDegree_map], ρ, hρ, y, hy,
    fun u hu => ?_⟩
  rw [← core_map_compRingHom_evalRingHom, ← hFdef, hprod u hu]

/-- A reducible monic rational polynomial splitting over `ℂ` as `∏ i, (X - C (y i))` has a monic
factor whose image over `ℂ` is the sub-product over a proper nonempty set of indices. -/
theorem core_exists_finset_of_not_irreducible {n : ℕ} (f : ℚ[X]) (hf : f.Monic) (y : Fin n → ℂ)
    (hfC : f.map (algebraMap ℚ ℂ) = ∏ i, (X - C (y i))) (h0 : 0 < n) (hred : ¬ Irreducible f) :
    ∃ A : ℚ[X], A.Monic ∧ A ∣ f ∧ ∃ S : Finset (Fin n),
      A.map (algebraMap ℚ ℂ) = ∏ i ∈ S, (X - C (y i)) ∧ S.card = A.natDegree ∧
        0 < S.card ∧ S.card < n := by
  have hn : f.natDegree = n := by
    rw [← natDegree_map (algebraMap ℚ ℂ), hfC, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, hAm, hAf, hA0, hAn⟩ := core_exists_monic_factor f hf (by omega) hred
  obtain ⟨S, hS⟩ := exists_finset_eq_prod_of_dvd y (A.map (algebraMap ℚ ℂ)) (hAm.map _)
    (hfC ▸ Polynomial.map_dvd _ hAf)
  have hScard : S.card = A.natDegree := by
    rw [← natDegree_map (algebraMap ℚ ℂ) (p := A), hS, natDegree_finsetProd_X_sub_C_eq_card]
  exact ⟨A, hAm, hAf, S, hS, hScard, by omega, by omega⟩

/-- Let `p ∈ ℚ[t][Y]` be monic, irreducible and of positive degree in `Y`. There is a nonzero
`c ∈ ℚ[t]` such that for every `t0 ∈ ℚ` with `c(t0) ≠ 0` there are finitely many sets `Q i ⊆ ℕ`,
lengths `L i`, thresholds `X0 i` and a bound `N1` with the following properties: no `Q i`
contains an arithmetic progression `x, x + r, …, x + (L i - 1) r` with `0 < r ≤ x` and
`X0 i ≤ x`, and every `N ≥ N1` for which `p(t0 + 1 / N, Y)` is reducible lies in some `Q i`. -/
theorem reducible_spec_covered (p : ℚ[X][X]) (hm : p.Monic) (hirr : Irreducible p)
    (hdeg : 0 < p.natDegree) :
    ∃ c : ℚ[X], c ≠ 0 ∧ ∀ t0 : ℚ, c.eval t0 ≠ 0 →
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → ℕ → Prop) (L X0 : ι → ℕ) (N1 : ℕ),
        (∀ i x r, 0 < r → r ≤ x → X0 i ≤ x → ¬ ∀ j < L i, Q i (x + j * r)) ∧
        ∀ N : ℕ, N1 ≤ N → ¬ Irreducible (p.map (evalRingHom (t0 + 1 / (N : ℚ)))) →
          ∃ i, Q i N := by
  obtain ⟨c, hc, hsep⟩ := exists_ne_zero_separable_map p hirr hdeg
  refine ⟨c, hc, fun t0 ht0 => ?_⟩
  obtain ⟨n, hn, ρ, hρ, y, hy, hprod⟩ := core_exists_analytic_roots_shift p hm t0 (hsep t0 ht0)
  obtain ⟨c', D, hc', hint⟩ := exists_integral_scaling p hm t0
  set R : NNReal := ⟨ρ / 2, by positivity⟩
  have hR : 0 < R := NNReal.coe_pos.mp (half_pos hρ)
  have hRρ : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hRρ' : Metric.ball (0 : ℂ) R ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_closedBall.trans hRρ
  set B : Finset (Fin n) → ℂ → ℂ[X] := fun S u => ∏ i ∈ S, (X - C (y i u))
  have hBm : ∀ S u, (B S u).Monic := fun S u => monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hBdeg : ∀ S u, (B S u).natDegree = S.card := fun S u =>
    natDegree_finsetProd_X_sub_C_eq_card S _
  have hpS : ∀ S j, HasFPowerSeriesOnBall (fun u => (B S u).coeff j)
      (cauchyPowerSeries (fun u => (B S u).coeff j) 0 R) 0 R := fun S j =>
    ((core_differentiableOn_coeff_prod y _ hy S j).mono hRρ).hasFPowerSeriesOnBall hR
  have hBdvd : ∀ S, ∀ u ∈ Metric.ball (0 : ℂ) R,
      B S u ∣ (p.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t0 : ℂ) + u)) := by
    intro S u hu
    rw [hprod u (hRρ' hu)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  let ι := {S : Finset (Fin n) // 0 < S.card ∧ S.card < n}
  let Q : ι → ℕ → Prop := fun S N => 0 < N ∧ 1 / (N : ℂ) ∈ Metric.ball (0 : ℂ) R ∧
    ∀ j ≤ S.1.card, ∃ z : ℤ,
      ((c' : ℂ) * (N : ℂ) ^ D) ^ (S.1.card - j) * (B S.1 (1 / (N : ℂ))).coeff j = z
  have key : ∀ S : ι, ∃ L X0 : ℕ, ∀ x r : ℕ, 0 < r → r ≤ x → X0 ≤ x →
      ¬ ∀ j < L, Q S (x + j * r) := fun S =>
    core_noAP_of_dvd p hm hirr t0 (B S.1) S.1.card S.2.1 (hn ▸ S.2.2) (hBm S.1) (hBdeg S.1)
      R hR (hBdvd S.1) _ (hpS S.1) c' D hc'
  choose L X0 hLX using key
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 / ρ)
  refine ⟨ι, inferInstance, Q, L, X0, N1, hLX, fun N hN hred => ?_⟩
  obtain ⟨hNpos, hNball⟩ : 0 < N ∧ 1 / (N : ℂ) ∈ Metric.ball (0 : ℂ) R :=
    core_one_div_mem_ball hρ hN1 hN
  have hfC : (p.map (evalRingHom (t0 + 1 / (N : ℚ)))).map (algebraMap ℚ ℂ) =
      ∏ i, (X - C (y i (1 / (N : ℂ)))) := by
    rw [core_map_map_evalRingHom, ← hprod _ (hRρ' hNball)]
    push_cast; rfl
  obtain ⟨A, hAm, hAf, S, hS, hScard, hS0, hSn⟩ := core_exists_finset_of_not_irreducible _
    (hm.map _) (fun i => y i (1 / (N : ℂ))) hfC (by omega) hred
  refine ⟨⟨S, hS0, hSn⟩, hNpos, hNball, fun j hj => ?_⟩
  obtain ⟨z, hz⟩ := hint N hNpos A hAm hAf j (by simp only at hj; omega)
  refine ⟨z, ?_⟩
  change ((c' : ℂ) * (N : ℂ) ^ D) ^ (S.card - j) *
    (∏ i ∈ S, (X - C (y i (1 / (N : ℂ))))).coeff j = z
  rw [← hS, coeff_map, eq_ratCast, hScard]
  exact_mod_cast hz

end BlockCountsUnitEquation.HIT
