/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Monic divisors of a split polynomial

A monic divisor of `∏ᵢ (X - yᵢ)` over `ℂ` is `∏_{i ∈ S} (X - yᵢ)` for some `S`.

## Main results

* `exists_finset_eq_prod_of_dvd`: A monic divisor of `∏ i, (X - C (y i))` in `ℂ[X]` is
  `∏ i ∈ S, (X - C (y i))` for some finite set `S` of indices.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- For every finite set `s` of indices, a monic divisor of `∏ i ∈ s, (X - C (y i))` in `ℂ[X]` is
`∏ i ∈ t, (X - C (y i))` for some `t ⊆ s`. -/
theorem subProduct_helper {n : ℕ} (y : Fin n → ℂ) :
    ∀ (s : Finset (Fin n)) (B : ℂ[X]), B.Monic →
      B ∣ ∏ i ∈ s, (X - C (y i)) →
      ∃ t : Finset (Fin n), t ⊆ s ∧ B = ∏ i ∈ t, (X - C (y i)) := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro B hB hdvd
    simp only [Finset.prod_empty] at hdvd
    have : B = 1 := by
      have hu : IsUnit B := isUnit_of_dvd_one hdvd
      exact (hB.eq_one_of_isUnit hu)
    exact ⟨∅, by simp, by simp [this]⟩
  | insert a s ha ih =>
    intro B hB hdvd
    rw [Finset.prod_insert ha] at hdvd
    set p : ℂ[X] := X - C (y a) with hp
    have hpprime : Prime p := Polynomial.prime_X_sub_C (y a)
    by_cases hda : p ∣ B
    · obtain ⟨B', hB'⟩ := hda
      have hpm : p.Monic := monic_X_sub_C _
      have hpne : p ≠ 0 := hpm.ne_zero
      have hB'monic : B'.Monic := by
        have hBp : B = p * B' := hB'
        rw [hBp] at hB
        exact hpm.of_mul_monic_left hB
      have hdvd' : B' ∣ ∏ i ∈ s, (X - C (y i)) := by
        rw [hB'] at hdvd
        exact (mul_dvd_mul_iff_left hpne).mp hdvd
      obtain ⟨t, hts, hBt⟩ := ih B' hB'monic hdvd'
      have hat : a ∉ t := fun h => ha (hts h)
      refine ⟨insert a t, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact h ▸ Finset.mem_insert_self a s
        · exact Finset.mem_insert_of_mem (hts h)
      · rw [Finset.prod_insert hat, ← hBt, ← hB']
    · have hcop : IsCoprime B p := ((hpprime.coprime_iff_not_dvd).mpr hda).symm
      have hdvdD : B ∣ ∏ i ∈ s, (X - C (y i)) :=
        hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨t, hts, hBt⟩ := ih B hB hdvdD
      exact ⟨t, hts.trans (Finset.subset_insert _ _), hBt⟩

/-- A monic divisor of `∏ i, (X - C (y i))` in `ℂ[X]` is `∏ i ∈ S, (X - C (y i))` for some finite
set `S` of indices. -/
theorem exists_finset_eq_prod_of_dvd {n : ℕ} (y : Fin n → ℂ) (B : ℂ[X]) (hB : B.Monic)
    (hdvd : B ∣ ∏ i, (X - C (y i))) :
    ∃ S : Finset (Fin n), B = ∏ i ∈ S, (X - C (y i)) := by
  obtain ⟨t, _, hBt⟩ := subProduct_helper y Finset.univ B hB hdvd
  exact ⟨t, hBt⟩


end BlockCountsUnitEquation.HIT
