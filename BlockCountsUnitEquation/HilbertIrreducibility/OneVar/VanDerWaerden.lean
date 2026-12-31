/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Avoiding finitely many sets without long arithmetic progressions

If finitely many predicates `Q i` on `ℕ` each hold along no long arithmetic progression whose
difference is at most its start (beyond `X0 i`), then some `N ≥ N0` satisfies none of them.
The proof applies van der Waerden's theorem in the form
`Combinatorics.exists_mono_homothetic_copy`.

## Main results

* `BlockCountsUnitEquation.HIT.exists_forall_not_of_noAP`: if each of finitely many predicates
  on `ℕ` holds along no long arithmetic progression, then arbitrarily large `N` satisfy none.
-/

@[expose] public section

namespace BlockCountsUnitEquation.HIT

/-- Any finite colouring of `ℕ` has a monochromatic progression
`x, x + a, …, x + (ℓ - 1) * a` with `0 < a ≤ x` and `X ≤ x`. -/
theorem exists_mono_arithProgression {κ : Type*} [Finite κ] (C : ℕ → κ) (ℓ X : ℕ) :
    ∃ x a c, 0 < a ∧ a ≤ x ∧ X ≤ x ∧ ∀ t < ℓ, C (x + t * a) = c := by
  obtain ⟨D, hXD, hD1⟩ : ∃ D, X ≤ D ∧ 1 ≤ D := ⟨max X 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨a, ha, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy (Finset.Ico D (D + ℓ)) C
  have hD : D ≤ a * D := Nat.le_mul_of_pos_left D ha
  have haD : a ≤ a * D := Nat.le_mul_of_pos_right a hD1
  refine ⟨a * D + b, a, c, ha, by omega, by omega, fun t ht => ?_⟩
  have := hc (D + t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rwa [smul_eq_mul, show a * (D + t) + b = a * D + b + t * a by ring] at this

/-- Let `ι` be finite and, for each `i : ι`, let `Q i` be a predicate on `ℕ` that holds along no
arithmetic progression `x, x + r, …, x + (L i - 1) * r` with `0 < r ≤ x` and `X0 i ≤ x`. Then for
every `N0` there is some `N ≥ N0` such that `Q i N` fails for every `i`. -/
theorem exists_forall_not_of_noAP {ι : Type*} [Finite ι] (Q : ι → ℕ → Prop) (L X0 : ι → ℕ)
    (hQ : ∀ i x r, 0 < r → r ≤ x → X0 i ≤ x → ¬ ∀ j < L i, Q i (x + j * r)) (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ ∀ i, ¬ Q i N := by
  by_contra! h
  obtain ⟨ℓ, hℓ⟩ := Finite.exists_le L
  obtain ⟨X, hX⟩ := Finite.exists_le X0
  obtain ⟨i₀, -⟩ := h N0 le_rfl
  obtain ⟨x, a, i, ha, hax, hXx, hc⟩ := exists_mono_arithProgression
    (fun N => if hN : N0 ≤ N then Classical.choose (h N hN) else i₀) ℓ (max N0 X)
  refine hQ i x a ha hax ((hX i).trans (max_le_iff.mp hXx).2) fun j hj => ?_
  have hN : N0 ≤ x + j * a := (max_le_iff.mp hXx).1.trans (Nat.le_add_right _ _)
  have hcol := hc j (hj.trans_le (hℓ i))
  simp only [dite_eq_left hN] at hcol
  rw [← hcol]
  exact Classical.choose_spec (h _ hN)

end BlockCountsUnitEquation.HIT
