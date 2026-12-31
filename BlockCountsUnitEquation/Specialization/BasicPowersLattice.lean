/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Saturated subgroups of `ℤ ^ b` with trivial intersection

If a family of saturated subgroups of `ℤ ^ b` has trivial intersection, so does a finite
subfamily (saturated subgroups are determined by their `ℚ`-spans, and ranks are bounded by `b`).
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- A family of saturated subgroups of `ℤ ^ b` (given by predicates closed under `0`, `+`, `-`
and division by nonzero integers) with trivial intersection has a finite subfamily with trivial
intersection. -/
theorem exists_finset_forall_eq_zero_of_saturated {ι : Type*} {b : ℕ}
    (P : ι → (Fin b → ℤ) → Prop) (h0 : ∀ i, P i 0)
    (hadd : ∀ i x y, P i x → P i y → P i (x + y)) (hneg : ∀ i x, P i x → P i (-x))
    (hsat : ∀ i (a : ℤ) x, a ≠ 0 → P i (a • x) → P i x)
    (hall : ∀ x, (∀ i, P i x) → x = 0) :
    ∃ s : Finset ι, ∀ x, (∀ i ∈ s, P i x) → x = 0 := by
  classical
  -- The saturated subgroup cut out by `P i`, as a `ℤ`-submodule.
  let G : ι → AddSubgroup (Fin b → ℤ) := fun i =>
    { carrier := {x | P i x}
      zero_mem' := h0 i
      add_mem' := fun {x y} hx hy => hadd i x y hx hy
      neg_mem' := fun {x} hx => hneg i x hx }
  let S : Finset ι → Submodule ℤ (Fin b → ℤ) := fun s => ⨅ i ∈ s, (G i).toIntSubmodule
  have memS : ∀ s x, x ∈ S s ↔ ∀ i ∈ s, P i x := fun s x => by
    simp only [S, Submodule.mem_iInf]
    rfl
  have hex : ∃ n, ∃ s : Finset ι, Module.finrank ℤ (S s) = n := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun x hx => ?_⟩
  by_contra hx0
  obtain ⟨j, hj⟩ := not_forall.1 (mt (hall x) hx0)
  set T := S (insert j s)
  have hTS : T ≤ S s := fun y hy =>
    (memS s y).2 fun i hi => (memS _ y).1 hy i (Finset.mem_insert_of_mem hi)
  have hle : Module.finrank ℤ T ≤ Module.finrank ℤ (S s) := Submodule.finrank_mono hTS
  have hge : Module.finrank ℤ (S s) ≤ Module.finrank ℤ T := hs ▸ Nat.find_min' hex ⟨_, rfl⟩
  let T' : Submodule ℤ (S s) := T.comap (S s).subtype
  have hT' : Module.finrank ℤ T' = Module.finrank ℤ T :=
    (Submodule.comapSubtypeEquivOfLe hTS).finrank_eq
  have hQ : Module.finrank ℤ (S s ⧸ T') = 0 := by
    have := T'.finrank_quotient_add_finrank
    omega
  obtain ⟨a, ha, hax⟩ :=
    Module.finrank_eq_zero_iff.1 hQ (Submodule.Quotient.mk ⟨x, (memS s x).2 hx⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax
  exact hj (hsat j a x ha ((memS (insert j s) (a • x)).1 hax j (Finset.mem_insert_self j s)))

end BlockCountsUnitEquation
