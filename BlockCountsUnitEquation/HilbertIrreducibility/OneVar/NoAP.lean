/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.FiniteDifference
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.Asymptotics

/-!
# No long progression of integer values

If `h(u) = Σ aₗ uˡ` and `Re aₗ ≠ 0` for some `l > m`, the values `Re (N^m h(1/N))` are integers
along no arithmetic progression of length `m + 2` whose difference is at most its (large) start:
the `(m+1)`-st forward difference is an integer, and it equals `r^{m+1} ψ^{(m+1)}(ξ)`, which is
nonzero and smaller than `1`.
-/

@[expose] public section

namespace BlockCountsUnitEquation.HIT

/-- If `h` has power series `pS` at `0` and `Re (pS.coeff l) ≠ 0` for some `l > m`, then there are
`L` and `X0` such that for all naturals `x ≥ X0` and `0 < r ≤ x`, the values
`Re ((x + j r)^m h(1 / (x + j r)))` for `j < L` are not all integers. -/
theorem noAP_of_coeff_re_ne_zero {h : ℂ → ℂ} {pS : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ENNReal} (hh : HasFPowerSeriesOnBall h pS 0 ρ) (m l : ℕ) (hl : m < l)
    (hre : (pS.coeff l).re ≠ 0) :
    ∃ L X0 : ℕ, ∀ x r : ℕ, 0 < r → r ≤ x → X0 ≤ x →
      ¬ ∀ j < L, ∃ z : ℤ,
        ((((x + j * r : ℕ) : ℂ)) ^ m * h (1 / ((x + j * r : ℕ) : ℂ))).re = z := by
  obtain ⟨X0', C, hX0', hA⟩ := iteratedDeriv_re_inv_asymp hh m l hl hre
  set ψ : ℝ → ℝ := fun x : ℝ => ((x : ℂ) ^ m * h (1 / (x : ℂ))).re with hψ
  refine ⟨m + 2, ⌈max X0' C⌉₊ + 1, fun x r hr hrx hx hz => ?_⟩
  have hxR : max X0' C < (x : ℝ) := by
    have h2 : ((⌈max X0' C⌉₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at h2
    linarith [Nat.le_ceil (max X0' C)]
  obtain ⟨hX0x, hCx⟩ := max_lt_iff.mp hxR
  have hx0 : (0 : ℝ) < x := hX0'.trans hX0x
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrxR : (r : ℝ) ≤ x := by exact_mod_cast hrx
  have hint : ∃ n : ℤ, ∑ i ∈ Finset.range (m + 1 + 1),
      (-1 : ℝ) ^ (m + 1 - i) * ((m + 1).choose i : ℝ) * ψ (x + i * r) = n := by
    refine Finset.sum_induction _ (fun y : ℝ => ∃ n : ℤ, y = (n : ℝ)) ?_ ⟨0, by simp⟩ ?_
    · rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, by push_cast; ring⟩
    · intro i hi
      obtain ⟨z, hz⟩ := hz i (Finset.mem_range.mp hi)
      refine ⟨(-1) ^ (m + 1 - i) * ((m + 1).choose i : ℤ) * z, ?_⟩
      rw [show ψ (x + i * r) = z by rw [← hz, hψ]; push_cast; rfl]
      push_cast
      ring
  obtain ⟨n, hn⟩ := hint
  obtain ⟨ξ, hξ, hS⟩ := exists_fwdDiff_iter_eq ψ (m + 1) x r hrR
    fun k hk t ht => (hA t (hX0x.le.trans ht.1)).1 k (Nat.lt_succ_iff.mp hk)
  have hxξ : (x : ℝ) ≤ ξ := hξ.1
  have hξ0 : (0 : ℝ) < ξ := lt_of_lt_of_le hx0 hxξ
  obtain ⟨_, hne, hle⟩ := hA ξ (hX0x.le.trans hxξ)
  rw [hS] at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_eq_zero, pow_eq_zero_iff', ne_eq] at hn
    rcases hn with ⟨h1, _⟩ | h1
    · exact hrR.ne' h1
    · exact hne h1
  have hC : 0 ≤ C := (div_nonneg_iff.mp ((abs_nonneg _).trans hle)).elim And.left
    fun h => absurd h.2 (not_le.mpr (pow_pos hξ0 _))
  have hbound : |(n : ℝ)| < 1 := by
    rw [← hn, abs_mul, abs_of_pos (pow_pos hrR _)]
    calc (r : ℝ) ^ (m + 1) * |iteratedDeriv (m + 1) ψ ξ|
        ≤ (x : ℝ) ^ (m + 1) * (C / (x : ℝ) ^ (m + 2)) :=
          mul_le_mul (pow_le_pow_left₀ hrR.le hrxR _)
            (hle.trans (div_le_div_of_nonneg_left hC (pow_pos hx0 _)
              (pow_le_pow_left₀ hx0.le hxξ _)))
            (abs_nonneg _) (pow_nonneg hx0.le _)
      _ = C / x := by
          field_simp
          ring
      _ < 1 := (div_lt_one hx0).mpr hCx
  exact hn0 (Int.abs_lt_one_iff.mp (by exact_mod_cast hbound))

end BlockCountsUnitEquation.HIT
