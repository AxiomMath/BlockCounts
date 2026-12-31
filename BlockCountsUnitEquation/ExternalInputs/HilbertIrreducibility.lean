/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Hilbert's irreducibility theorem over `ℚ`, as a hypothesis

`HilbertIrreducibility` is the form of Hilbert's irreducibility theorem that Lemma 3.1 of Report 3
uses: finitely many polynomials `p ∈ ℚ[t₁, …, t_m][Y]`, each irreducible over `ℚ(t₁, …, t_m)`,
have a common rational specialization `t ↦ q ∈ ℚ^m` at which every `p(q, Y)` is irreducible over
`ℚ`, and `q` may be taken off the zero set of any given nonzero `g ∈ ℚ[t]`. This is the statement
that `ℚ` is Hilbertian with Hilbert sets Zariski-dense (Fried–Jarden, *Field Arithmetic*,
Chapters 12–13; Lang, *Fundamentals of Diophantine Geometry*, Chapter 9; Serre, *Topics in Galois
Theory*, §3.4); separability is automatic in characteristic zero.

Mathlib does not have Hilbert's irreducibility theorem, so the general-centre theorems take
`(hHIT : HilbertIrreducibility)` as an explicit hypothesis. It is proved in
`BlockCountsUnitEquation/HilbertIrreducibility/`, as
`BlockCountsUnitEquation.HIT.hilbertIrreducibility`, which discharges the hypothesis.
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- **Hilbert's irreducibility theorem over `ℚ`** (simultaneous form, avoiding a hypersurface). -/
def HilbertIrreducibility : Prop :=
  ∀ (m : ℕ) (P : Finset (Polynomial (MvPolynomial (Fin m) ℚ))) (g : MvPolynomial (Fin m) ℚ),
    g ≠ 0 →
    (∀ p ∈ P, Irreducible (p.map (algebraMap (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ))))) →
    ∃ q : Fin m → ℚ, MvPolynomial.eval q g ≠ 0 ∧
      ∀ p ∈ P, Irreducible (p.map (MvPolynomial.eval q))

end BlockCountsUnitEquation
