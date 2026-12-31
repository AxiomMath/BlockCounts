/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Hilbert irreducibility: the intermediate statements

* `HIT.TwoVar`: the two-variable form (specialize `X` in `ℚ[X][Y]`);
* `HIT.MonicTwoVar`: the same for polynomials monic in `Y`;
* `HIT.Mv n`: the `n`-parameter form for polynomials irreducible in `ℚ[t₁,…,tₙ][Y]`;
* `HIT.spec0 b`: specialization of the first variable of `ℚ[t₀,…,tₙ]` at `b`.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- Hilbert irreducibility in two variables: finitely many irreducible `p ∈ ℚ[X][Y]` of positive
`Y`-degree have a common specialization `X ↦ b` at which all stay irreducible, off the zeros of a
nonzero `g`. -/
def TwoVar : Prop :=
  ∀ (P : Finset ℚ[X][X]) (g : ℚ[X]), g ≠ 0 → (∀ p ∈ P, Irreducible p ∧ 0 < p.natDegree) →
    ∃ b : ℚ, g.eval b ≠ 0 ∧ ∀ p ∈ P, Irreducible (p.map (evalRingHom b))

/-- `TwoVar` restricted to polynomials monic in `Y`. -/
def MonicTwoVar : Prop :=
  ∀ (P : Finset ℚ[X][X]) (g : ℚ[X]), g ≠ 0 →
    (∀ p ∈ P, p.Monic ∧ Irreducible p ∧ 0 < p.natDegree) →
    ∃ b : ℚ, g.eval b ≠ 0 ∧ ∀ p ∈ P, Irreducible (p.map (evalRingHom b))

/-- Hilbert irreducibility with `n` parameters, for polynomials irreducible in
`ℚ[t₁,…,tₙ][Y]` of positive `Y`-degree, avoiding the zeros of a nonzero `g ∈ ℚ[t][Y]`. -/
def Mv (n : ℕ) : Prop :=
  ∀ (P : Finset (MvPolynomial (Fin n) ℚ)[X]) (g : (MvPolynomial (Fin n) ℚ)[X]), g ≠ 0 →
    (∀ p ∈ P, Irreducible p ∧ 0 < p.natDegree) →
    ∃ q : Fin n → ℚ, g.map (MvPolynomial.eval q) ≠ 0 ∧
      ∀ p ∈ P, Irreducible (p.map (MvPolynomial.eval q))

/-- Specialization of the first variable of `ℚ[t₀,…,tₙ]` at `b`. -/
noncomputable def spec0 {n : ℕ} (b : ℚ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C b) MvPolynomial.X)

end BlockCountsUnitEquation.HIT
