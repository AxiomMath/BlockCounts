/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
import Mathlib

/-!
# Challenge: the triple-logarithm weak block bound (Report 3, Theorem 1.1)

A self-contained statement on Mathlib alone, for `lake comparator` (see `comparator.json`). The
proof is in `Solution.lean`. Nothing imports this file.

Let `D` be a division ring of characteristic zero, finite-dimensional over its centre `K`, let
`F, G ⊆ Dˣ` be finite, nonempty and *expanding*, and let `a, a', b, b' ∈ Dˣ`. Consider the unit
equation `a f a' + b g b' = 1` with `f ∈ ⟨F⟩` and `g ∈ ⟨G⟩`, where `⟨S⟩` is the semigroup generated
by `S`. The theorem: there is `c > 0` such that only finitely many solutions `(f, g)` satisfy
`B(f, g) ≤ c · log log log n(f, g)`. Here
`n(f, g) = ℓ_F(f) + ℓ_G(g)` is the sum of the word lengths, and
`B(f, g) = min(B_F(f), B_G(g))` is the smaller block count.

The scale is the raw `Real.log (Real.log (Real.log n))`. The problem extends `L₃` by `1` for small
`n`, but that changes the set only by solutions with bounded `n`, which are finitely many.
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
  sorry

end BlockCountsChallenge
