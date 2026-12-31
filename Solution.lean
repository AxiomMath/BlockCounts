/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
import Mathlib
import Discharge

/-!
# Solution: the triple-logarithm weak block bound (Report 3, Theorem 1.1)

The definitions and the theorem of `Challenge.lean`, verbatim, with the theorem proved from the
unconditional weak block bound `BlockCountsUnitEquation.Unconditional.weakBlockBound_scaleL_three`.
-/

namespace BlockCountsChallenge

variable {M : Type*} [Monoid M]

/-- `w = [(s₁, e₁), …, (s_r, e_r)]` is a block expression of `z` over `S`: every `sᵢ ∈ S`, every
`eᵢ > 0`, and `z = s₁ ^ e₁ ⋯ s_r ^ e_r`. Adjacent letters may coincide. -/
def IsBlockExpression (S : Set M) (z : M) (w : List (M × ℕ)) : Prop :=
  (∀ p ∈ w, p.1 ∈ S ∧ 0 < p.2) ∧ (w.map fun p ↦ p.1 ^ p.2).prod = z

/-- The word length `ℓ_S(z)`: the least `e₁ + ⋯ + e_r` over all block expressions of `z`. -/
noncomputable def wordLength (S : Set M) (z : M) : ℕ :=
  sInf {l | ∃ w, IsBlockExpression S z w ∧ (w.map Prod.snd).sum = l}

/-- The block count `B_S(z)`: the least `r` over all block expressions of `z`. -/
noncomputable def blockCount (S : Set M) (z : M) : ℕ :=
  sInf {r | ∃ w, IsBlockExpression S z w ∧ w.length = r}

/-- `S` is expanding over `K`: `det_K (L_z) ≠ 1` for every `z ∈ ⟨S⟩`, where `L_z : u ↦ z u`. -/
def IsExpanding (K : Type*) {D : Type*} [Field K] [Ring D] [Algebra K D] (S : Set D) : Prop :=
  ∀ z ∈ Subsemigroup.closure S, LinearMap.det (LinearMap.mulLeft K z) ≠ 1

namespace Bridge

open BlockCountsUnitEquation Filter

theorem isBlockExpression_eq {M : Type*} [Monoid M] :
    @BlockCountsChallenge.IsBlockExpression M _ = @BlockCountsUnitEquation.IsBlockExpression M _ :=
  rfl

theorem wordLength_eq {M : Type*} [Monoid M] :
    @BlockCountsChallenge.wordLength M _ = @BlockCountsUnitEquation.wordLength M _ :=
  rfl

theorem blockCount_eq {M : Type*} [Monoid M] :
    @BlockCountsChallenge.blockCount M _ = @BlockCountsUnitEquation.blockCount M _ :=
  rfl

theorem isExpanding_iff (K : Type*) {D : Type*} [Field K] [Ring D] [Algebra K D] (S : Set D) :
    BlockCountsChallenge.IsExpanding K S ↔ BlockCountsUnitEquation.IsExpanding K S :=
  Iff.rfl

/-- `iteratedLog 3` is the raw triple logarithm. -/
theorem iteratedLog_three (x : ℝ) : iteratedLog 3 x = Real.log (Real.log (Real.log x)) :=
  rfl

/-- The challenge's set is contained in the library's set for `scaleL 3` and the same `c`, up to
the solutions with `n` below the point where `scaleL 3` is the raw triple logarithm. -/
theorem weak_block_bound_triple_log (K D : Type) [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (F G : Finset D) (hF : F.Nonempty) (hG : G.Nonempty) (hF₀ : (0 : D) ∉ F) (hG₀ : (0 : D) ∉ G)
    (hFexp : BlockCountsChallenge.IsExpanding K (F : Set D))
    (hGexp : BlockCountsChallenge.IsExpanding K (G : Set D))
    (a a' b b' : D) (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      {p : D × D | p.1 ∈ Subsemigroup.closure (F : Set D) ∧
        p.2 ∈ Subsemigroup.closure (G : Set D) ∧ a * p.1 * a' + b * p.2 * b' = 1 ∧
        (min (BlockCountsChallenge.blockCount (F : Set D) p.1)
            (BlockCountsChallenge.blockCount (G : Set D) p.2) : ℝ) ≤
          c * Real.log (Real.log (Real.log
            ((BlockCountsChallenge.wordLength (F : Set D) p.1 +
              BlockCountsChallenge.wordLength (G : Set D) p.2 : ℕ) : ℝ)))}.Finite := by
  have hdat : IsBlockDatum K F G a a' b b' :=
    ⟨hF, hG, hF₀, hG₀, ha, ha', hb, hb', (isExpanding_iff K _).1 hFexp,
      (isExpanding_iff K _).1 hGexp⟩
  obtain ⟨c, hc, hfin⟩ := Unconditional.weakBlockBound_scaleL_three K D F G a a' b b' hdat
  refine ⟨c, hc, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (scaleL_eventuallyEq_iteratedLog 3)
  refine (hfin.union (finite_setOf_solutionLength_le F G a a' b b' N)).subset ?_
  rintro p ⟨hf, hg, heq, hB⟩
  rw [blockCount_eq, wordLength_eq] at hB
  by_cases hn : N ≤ solutionLength (F : Set D) G p
  · refine Or.inl ⟨⟨hf, hg, heq⟩, ?_⟩
    have h3 : scaleL 3 (solutionLength (F : Set D) G p) =
        Real.log (Real.log (Real.log (solutionLength (F : Set D) G p : ℝ))) :=
      (hN _ hn).trans (iteratedLog_three _)
    change (solutionBlocks (F : Set D) G p : ℝ) ≤ c * scaleL 3 (solutionLength (F : Set D) G p)
    rw [h3, solutionBlocks, Nat.cast_min]
    exact hB
  · exact Or.inr ⟨⟨hf, hg, heq⟩, by omega⟩

end Bridge

/-- **Report 3, Theorem 1.1** (the weak block bound for `φ = L₃`). -/
theorem weak_block_bound_triple_log (K D : Type) [Field K] [CharZero K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (F G : Finset D) (hF : F.Nonempty) (hG : G.Nonempty) (hF₀ : (0 : D) ∉ F) (hG₀ : (0 : D) ∉ G)
    (hFexp : IsExpanding K (F : Set D)) (hGexp : IsExpanding K (G : Set D))
    (a a' b b' : D) (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      {p : D × D | p.1 ∈ Subsemigroup.closure (F : Set D) ∧
        p.2 ∈ Subsemigroup.closure (G : Set D) ∧ a * p.1 * a' + b * p.2 * b' = 1 ∧
        (min (blockCount (F : Set D) p.1) (blockCount (G : Set D) p.2) : ℝ) ≤
          c * Real.log (Real.log (Real.log
            ((wordLength (F : Set D) p.1 + wordLength (G : Set D) p.2 : ℕ) : ℝ)))}.Finite := by
  exact Bridge.weak_block_bound_triple_log K D F G hF hG hF₀ hG₀ hFexp hGexp a a' b b' ha ha' hb hb'

end BlockCountsChallenge
