/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.BlockBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Set.Finite.List

/-!
# Bounded `n` and the problem sheet's remark

Only finitely many solutions have `n(f, g) ≤ N` (the alphabets are finite). Consequently, the block
bound for `φ` with some constant `c > 0` gives the block bound for every `ψ = o(φ)` with every
constant: "if `ψ = o(φ)`, the weak bound for `φ` implies the strong bound for `ψ`".
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Filter Asymptotics

variable {D : Type*} [Ring D]

section Words

variable {M : Type*} [Monoid M]

/-- Every element of `⟨S⟩` has a block expression over `S`. -/
theorem exists_isBlockExpression_of_mem_closure {S : Set M} {z : M}
    (hz : z ∈ Subsemigroup.closure S) : ∃ w, IsBlockExpression S z w := by
  induction hz using Subsemigroup.closure_induction with
  | mem x hx => exact ⟨[(x, 1)], by simp [IsBlockExpression, hx]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w₁, hw₁, hp₁⟩ := hx
    obtain ⟨w₂, hw₂, hp₂⟩ := hy
    refine ⟨w₁ ++ w₂, ?_, by simp [hp₁, hp₂]⟩
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · exact hw₁ p h
    · exact hw₂ p h

/-- A block expression of total exponent `l` spells `z` as a product of `l` letters. -/
theorem exists_list_of_isBlockExpression {S : Set M} {z : M} {w : List (M × ℕ)}
    (hw : IsBlockExpression S z w) :
    ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.length = (w.map Prod.snd).sum ∧ l.prod = z := by
  obtain ⟨hmem, hprod⟩ := hw
  induction w generalizing z with
  | nil => exact ⟨[], by simp, by simp, by simpa using hprod⟩
  | cons p w ih =>
    obtain ⟨l, hl, hlen, hlp⟩ := ih (z := (w.map fun p ↦ p.1 ^ p.2).prod)
      (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq)) rfl
    refine ⟨List.replicate p.2 p.1 ++ l, ?_, by simp [hlen], ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact (hmem p (by simp)).1
      · exact hl x h
    · rw [← hprod]; simp [hlp]

/-- The elements of word length at most `N` that lie in `⟨S⟩`, for a finite alphabet `S`, are
finitely many. -/
theorem finite_setOf_mem_closure_wordLength_le (S : Finset M) (N : ℕ) :
    {z | z ∈ Subsemigroup.closure (S : Set M) ∧ wordLength (S : Set M) z ≤ N}.Finite := by
  have hfin : {l : List S | l.length ≤ N}.Finite := List.finite_length_le S N
  refine (hfin.image fun l ↦ (l.map Subtype.val).prod).subset ?_
  rintro z ⟨hz, hlen⟩
  obtain ⟨w, hw⟩ := exists_isBlockExpression_of_mem_closure hz
  have hne : {l | ∃ w, IsBlockExpression (S : Set M) z w ∧ (w.map Prod.snd).sum = l}.Nonempty :=
    ⟨_, w, hw, rfl⟩
  obtain ⟨w', hw', hsum⟩ := Nat.sInf_mem hne
  obtain ⟨l, hl, hll, hlp⟩ := exists_list_of_isBlockExpression hw'
  refine ⟨l.attach.map fun x ↦ ⟨x.1, hl x.1 x.2⟩, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, List.length_map, List.length_attach, hll, hsum]
    exact hlen
  · simp only [List.map_map]
    rw [← hlp]
    congr 1
    conv_rhs => rw [← List.attach_map_subtype_val l]
    rfl

end Words

/-- Only finitely many solutions have `n(f, g) ≤ N`. -/
theorem finite_setOf_solutionLength_le (F G : Finset D) (a a' b b' : D) (N : ℕ) :
    {p ∈ solutionSet (F : Set D) G a a' b b' | solutionLength (F : Set D) G p ≤ N}.Finite := by
  refine ((finite_setOf_mem_closure_wordLength_le F N).prod
    (finite_setOf_mem_closure_wordLength_le G N)).subset ?_
  rintro p ⟨⟨hf, hg, -⟩, hN⟩
  simp only [solutionLength] at hN
  exact ⟨⟨hf, by omega⟩, ⟨hg, by omega⟩⟩

/-- **The problem sheet's remark**, for one datum: if only finitely many solutions satisfy
`B ≤ c φ(n)` for some `c > 0`, `φ` is eventually nonnegative and `ψ = o(φ)`, then for every
`C > 0` only finitely many solutions satisfy `B ≤ C ψ(n)`. -/
theorem blockBoundHolds_of_isLittleO {F G : Finset D} {a a' b b' : D} {φ ψ : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hφc : BlockBoundHolds (F : Set D) G a a' b b' φ c)
    (hφ : ∀ᶠ n in atTop, 0 ≤ φ n) (hψ : ψ =o[atTop] φ) {C : ℝ} (hC : 0 < C) :
    BlockBoundHolds (F : Set D) G a a' b b' ψ C := by
  have hε : 0 < c / C := div_pos hc hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hψ.bound hε).and hφ)
  refine (hφc.union (finite_setOf_solutionLength_le F G a a' b b' N)).subset ?_
  rintro p ⟨hp, hB⟩
  by_cases hn : N ≤ solutionLength (F : Set D) G p
  · left
    refine ⟨hp, hB.trans ?_⟩
    obtain ⟨h1, h2⟩ := hN _ hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2] at h1
    calc C * ψ (solutionLength (F : Set D) G p)
        ≤ C * |ψ (solutionLength (F : Set D) G p)| := by gcongr; exact le_abs_self _
      _ ≤ C * (c / C * φ (solutionLength (F : Set D) G p)) := by gcongr
      _ = c * φ (solutionLength (F : Set D) G p) := by field_simp
  · right
    exact ⟨hp, by omega⟩

end BlockCountsUnitEquation
