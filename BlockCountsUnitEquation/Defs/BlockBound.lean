/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.Words
public import BlockCountsUnitEquation.Defs.Expanding
public import Mathlib.Algebra.Central.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

/-!
# The unit equation and the strong and weak block bounds

Fix a division algebra `D` of characteristic zero, finite-dimensional over its centre `K`,
elements `a, a', b, b' ∈ Dˣ` and finite nonempty `F, G ⊆ Dˣ`. The unit equation is
`a f a' + b g b' = 1` with `f ∈ ⟨F⟩`, `g ∈ ⟨G⟩`; a solution is the pair of elements `(f, g)`.
For a solution, `n(f, g) = ℓ_F f + ℓ_G g` and `B(f, g) = min (B_F f) (B_G g)`.

## Presentation of the data

* The centre is presented as a field `K` with `[Algebra K D] [Algebra.IsCentral K D]`
  (`Subalgebra.center K D = ⊥`), and `[FiniteDimensional K D]`.
* "Characteristic zero" is `[CharZero K]`; since `K → D` is injective this is the same as
  `D` having characteristic zero. Over a number field it is automatic.
* `D` and `K` live in `Type`.
* Units of `D` are its nonzero elements; `F`, `G` are `Finset D` not containing `0`.

`IsBlockDatum K F G a a' b b'` records the hypotheses on the data (nonempty, nonzero, expanding);
`BlockBoundHolds F G a a' b b' φ c` is the assertion of the problem sheet, that only finitely many
solutions satisfy `B(f, g) ≤ c φ (n(f, g))`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

section Datum

variable {D : Type*} [Ring D]

/-- The solutions `(f, g) ∈ ⟨F⟩ × ⟨G⟩` of `a f a' + b g b' = 1`, as pairs of elements. -/
def solutionSet (F G : Set D) (a a' b b' : D) : Set (D × D) :=
  {p | p.1 ∈ Subsemigroup.closure F ∧ p.2 ∈ Subsemigroup.closure G ∧
    a * p.1 * a' + b * p.2 * b' = 1}

/-- `n(f, g) = ℓ_F f + ℓ_G g`. -/
noncomputable def solutionLength (F G : Set D) (p : D × D) : ℕ :=
  wordLength F p.1 + wordLength G p.2

/-- `B(f, g) = min (B_F f) (B_G g)`. -/
noncomputable def solutionBlocks (F G : Set D) (p : D × D) : ℕ :=
  min (blockCount F p.1) (blockCount G p.2)

/-- The assertion "only finitely many solutions `(f, g)` satisfy `B(f, g) ≤ c φ (n(f, g))`". -/
def BlockBoundHolds (F G : Set D) (a a' b b' : D) (φ : ℕ → ℝ) (c : ℝ) : Prop :=
  {p ∈ solutionSet F G a a' b b' |
    (solutionBlocks F G p : ℝ) ≤ c * φ (solutionLength F G p)}.Finite

/-- The hypotheses on the data: `F`, `G` finite (as `Finset`s), nonempty, inside `Dˣ` and
expanding over `K`, and `a, a', b, b' ∈ Dˣ`. -/
structure IsBlockDatum (K : Type*) [Field K] [Algebra K D] (F G : Finset D) (a a' b b' : D) :
    Prop where
  nonempty_left : F.Nonempty
  nonempty_right : G.Nonempty
  zero_notMem_left : (0 : D) ∉ F
  zero_notMem_right : (0 : D) ∉ G
  a_ne_zero : a ≠ 0
  a'_ne_zero : a' ≠ 0
  b_ne_zero : b ≠ 0
  b'_ne_zero : b' ≠ 0
  expanding_left : IsExpanding K (F : Set D)
  expanding_right : IsExpanding K (G : Set D)

end Datum

/-- **The strong block bound** for the scale `φ`: for every datum (`D` a division algebra of
characteristic zero, finite-dimensional over its centre `K`) and every `c > 0`, only finitely many
solutions satisfy `B ≤ c φ(n)`. -/
def StrongBlockBound (φ : ℕ → ℝ) : Prop :=
  ∀ (K D : Type) [Field K] [CharZero K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (F G : Finset D) (a a' b b' : D), IsBlockDatum K F G a a' b b' →
    ∀ c : ℝ, 0 < c → BlockBoundHolds (F : Set D) G a a' b b' φ c

/-- **The weak block bound** for the scale `φ`: for every datum there is some `c > 0` such that
only finitely many solutions satisfy `B ≤ c φ(n)`. -/
def WeakBlockBound (φ : ℕ → ℝ) : Prop :=
  ∀ (K D : Type) [Field K] [CharZero K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (F G : Finset D) (a a' b b' : D), IsBlockDatum K F G a a' b b' →
    ∃ c : ℝ, 0 < c ∧ BlockBoundHolds (F : Set D) G a a' b b' φ c

/-- The strong block bound restricted to data whose centre `K` is a number field. -/
def StrongBlockBoundNumberField (φ : ℕ → ℝ) : Prop :=
  ∀ (K D : Type) [Field K] [NumberField K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (F G : Finset D) (a a' b b' : D),
    IsBlockDatum K F G a a' b b' → ∀ c : ℝ, 0 < c → BlockBoundHolds (F : Set D) G a a' b b' φ c

/-- The weak block bound restricted to data whose centre `K` is a number field. -/
def WeakBlockBoundNumberField (φ : ℕ → ℝ) : Prop :=
  ∀ (K D : Type) [Field K] [NumberField K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (F G : Finset D) (a a' b b' : D),
    IsBlockDatum K F G a a' b b' → ∃ c : ℝ, 0 < c ∧ BlockBoundHolds (F : Set D) G a a' b b' φ c

end BlockCountsUnitEquation
