/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.Defs

/-!
# The Kronecker step: specializing one parameter

From the two-variable theorem, one parameter of `ℚ[t₀,…,tₙ][Y]` can be specialized keeping
finitely many irreducible polynomials irreducible (of positive `Y`-degree) and a nonzero `g`
nonzero. Kronecker's substitution `tⱼ ↦ Z^{dʲ}`, `Y ↦ Zᵈⁿ` (`d` larger than every degree)
turns the remaining variables into one, and a factorization after specialization is pulled back
by reading base-`d` digits (Schinzel; cf. arXiv:1809.10977, Thm. 4).

## Main definitions

* `kronS d n`: the substitution `(k[t₁,…,tₙ])[Y] →+* k[Z]`, `tⱼ ↦ Z^{dʲ}`, `Y ↦ Z^{dⁿ}`;
* `kronK d n`: its additive digit section `k[Z] →+ (k[t₁,…,tₙ])[Y]`;
* `kronBnd d n u`: every `tⱼ`-degree of `u` is `< d`;
* `kronPhi n`: `ℚ[t₀,…,tₙ] ≃+* (ℚ[t₀])[t₁,…,tₙ]`.

## Main results

* `kronS_kronK`, `kronK_kronS`: `kronS ∘ kronK = id`, and `kronK ∘ kronS = id` on bounded
  polynomials;
* `kron_one`: the specialization argument for one irreducible polynomial;
* `kronecker_step`: assuming `TwoVar`, one parameter `t₀` of `ℚ[t₀,…,tₙ][Y]` can be specialized
  keeping finitely many irreducible polynomials irreducible and a nonzero `g` nonzero.

## Implementation notes

The substitution and its section are defined over an arbitrary coefficient ring `k`, and used
both for `k = ℚ[t₀]` and for `k = ℚ`; specializing `t₀ ↦ b` is then the map induced by
`evalRingHom b` on coefficients, and commutes with both (`kronS_map`, `kronK_map`). The
statement over `ℚ[t₀,…,tₙ]` is transported along `kronPhi`.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-! ### Base-`d` digits -/

/-- For `0 < d`, every `e` is the sum of its first `n` base-`d` digits `e / dʲ % d` times `dʲ`,
plus `dⁿ * (e / dⁿ)`. -/
theorem kron_digit_sum (d : ℕ) (hd : 0 < d) :
    ∀ (n e : ℕ), ∑ j : Fin n, e / d ^ (j : ℕ) % d * d ^ (j : ℕ) + d ^ n * (e / d ^ n) = e := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro e
    rw [Fin.sum_univ_succ]
    have h1 : ∀ j : Fin n, e / d ^ (j.succ : ℕ) % d * d ^ (j.succ : ℕ)
        = d * (e / d / d ^ (j : ℕ) % d * d ^ (j : ℕ)) := by
      intro j
      simp only [Fin.val_succ, pow_succ, Nat.div_div_eq_div_mul]
      rw [mul_comm (d ^ (j:ℕ)) d]
      ring
    simp only [h1, ← Finset.mul_sum]
    have h2 : d ^ (n + 1) * (e / d ^ (n + 1)) = d * (d ^ n * (e / d / d ^ n)) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm (d ^ n) d]
      ring
    rw [h2, add_assoc, ← mul_add, ih (e / d)]
    simp [Nat.mod_add_div]

/-- Uniqueness of base-`d` digits: if `a j < d` for all `j < n`, then `∑ⱼ aⱼ dʲ + dⁿ i` has
quotient `i` by `dⁿ` and `j`-th digit `aⱼ`. -/
theorem kron_digit_unique (d : ℕ) :
    ∀ (n : ℕ) (a : Fin n → ℕ) (i : ℕ), (∀ j, a j < d) →
      (∑ j : Fin n, a j * d ^ (j : ℕ) + d ^ n * i) / d ^ n = i ∧
      ∀ j : Fin n, (∑ j : Fin n, a j * d ^ (j : ℕ) + d ^ n * i) / d ^ (j : ℕ) % d = a j := by
  intro n
  induction n with
  | zero => intro a i _; simp
  | succ n ih =>
    intro a i ha
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    set E' := ∑ j : Fin n, a j.succ * d ^ (j : ℕ) + d ^ n * i with hE'
    have hE : ∑ j : Fin (n+1), a j * d ^ (j : ℕ) + d ^ (n+1) * i = a 0 + d * E' := by
      rw [Fin.sum_univ_succ, hE', mul_add, Finset.mul_sum]
      simp only [Fin.val_succ, Fin.val_zero, pow_zero, mul_one, pow_succ]
      rw [add_assoc]; congr 1; congr 1
      · apply Finset.sum_congr rfl; intro j _; ring
      · ring
    have hdiv : (a 0 + d * E') / d = E' := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (ha 0), zero_add]
    have hmod : (a 0 + d * E') % d = a 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
    obtain ⟨ih1, ih2⟩ := ih (fun j => a j.succ) i (fun j => ha _)
    rw [hE]
    refine ⟨?_, ?_⟩
    · rw [show d ^ (n + 1) = d * d ^ n by ring, ← Nat.div_div_eq_div_mul, hdiv, ih1]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hmod
      · rw [Fin.val_succ, show d ^ ((j : ℕ) + 1) = d * d ^ (j : ℕ) by ring,
          ← Nat.div_div_eq_div_mul, hdiv, ih2 j]

/-! ### Kronecker substitution and its digit section -/

section Kron

variable {k : Type*} [CommRing k] (d n : ℕ)

/-- The base-`d` digits `e / dʲ % d` (`j < n`) of `e`, as an exponent vector. -/
noncomputable def kronDigits (e : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => e / d ^ (j : ℕ) % d

/-- The `j`-th entry of `kronDigits d n e` is `e / dʲ % d`. -/
@[simp] theorem kronDigits_apply (e : ℕ) (j : Fin n) : kronDigits d n e j = e / d ^ (j : ℕ) % d :=
  rfl

/-- Kronecker substitution `tⱼ ↦ Z^{dʲ}`, `Y ↦ Z^{dⁿ}`. -/
noncomputable def kronS : (MvPolynomial (Fin n) k)[X] →+* k[X] :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom Polynomial.C fun j => Polynomial.X ^ d ^ (j : ℕ))
    (Polynomial.X ^ d ^ n)

/-- The digit section of the Kronecker substitution: `Z^e ↦ t^{digits e} Y^{e / dⁿ}`. -/
noncomputable def kronK : k[X] →+ (MvPolynomial (Fin n) k)[X] where
  toFun q := q.sum fun e c => monomial (e / d ^ n) (MvPolynomial.monomial (kronDigits d n e) c)
  map_zero' := by simp
  map_add' p q := by
    apply Polynomial.sum_add_index <;> intros <;> simp [map_add]

/-- All degrees in the variables `tⱼ` are `< d`. -/
def kronBnd (u : (MvPolynomial (Fin n) k)[X]) : Prop :=
  ∀ i j, MvPolynomial.degreeOf j (u.coeff i) < d

variable {d n}

/-- `kronK` sends `c Zᵉ` to `c t^{kronDigits d n e} Y^{e / dⁿ}`. -/
theorem kronK_monomial (e : ℕ) (c : k) :
    kronK d n (monomial e c) =
      monomial (e / d ^ n) (MvPolynomial.monomial (kronDigits d n e) c) := by
  simp [kronK, Polynomial.sum_monomial_index]

/-- `kronS` sends `c tᵐ Yⁱ` to `c Z^{∑ⱼ mⱼ dʲ + dⁿ i}`. -/
theorem kronS_monomial (i : ℕ) (m : Fin n →₀ ℕ) (c : k) :
    kronS d n (monomial i (MvPolynomial.monomial m c)) =
      monomial (∑ j, m j * d ^ (j : ℕ) + d ^ n * i) c := by
  simp only [kronS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp), ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, pow_add, mul_assoc]
  congr 2
  rw [Finset.sum_congr rfl (fun (j : Fin n) _ => mul_comm (d ^ (j : ℕ)) (m j))]

/-- For `0 < d`, `kronK d n` is a section of `kronS d n`: `kronS (kronK q) = q`. -/
theorem kronS_kronK (hd : 0 < d) (q : k[X]) : kronS d n (kronK d n q) = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial e c =>
    rw [kronK_monomial, kronS_monomial]
    simp only [kronDigits_apply, kron_digit_sum d hd n e]

/-- `kronK (kronS u) = u` for a monomial `u = c tᵐ Yⁱ` with every `mⱼ < d`. -/
theorem kronK_kronS_monomial (i : ℕ) (m : Fin n →₀ ℕ) (c : k) (hm : ∀ j, m j < d) :
    kronK d n (kronS d n (monomial i (MvPolynomial.monomial m c))) =
      monomial i (MvPolynomial.monomial m c) := by
  rw [kronS_monomial, kronK_monomial]
  obtain ⟨h1, h2⟩ := kron_digit_unique d n m i hm
  have h3 : kronDigits d n (∑ j, m j * d ^ (j : ℕ) + d ^ n * i) = m := by
    ext j; simp [h2 j]
  rw [h1, h3]

/-- `kronK (kronS u) = u` for every `u` satisfying `kronBnd d n u`. -/
theorem kronK_kronS (u : (MvPolynomial (Fin n) k)[X]) (hu : kronBnd d n u) :
    kronK d n (kronS d n u) = u := by
  have hu' : u = ∑ i ∈ u.support, ∑ m ∈ (u.coeff i).support,
      monomial i (MvPolynomial.monomial m ((u.coeff i).coeff m)) := by
    conv_lhs => rw [u.as_sum_support]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum, MvPolynomial.support_sum_monomial_coeff]
  rw [hu', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun m hm => kronK_kronS_monomial i m _ fun j =>
    (MvPolynomial.monomial_le_degreeOf j hm).trans_lt (hu i j)

/-- `kronK` sends a constant `a` to the constant `a`. -/
theorem kronK_C (a : k) : kronK d n (C a) = C (MvPolynomial.C a) := by
  rw [← Polynomial.monomial_zero_left, kronK_monomial]
  have h : kronDigits d n 0 = 0 := by ext j; simp
  simp [h]

/-- `kronK` sends `1` to `1`. -/
theorem kronK_one : kronK d n (1 : k[X]) = 1 := by
  simpa using kronK_C (d := d) (n := n) (1 : k)

/-- `kronK` is linear over constants: `kronK (a * q) = a * kronK q`. -/
theorem kronK_C_mul (a : k) (q : k[X]) :
    kronK d n (C a * q) = C (MvPolynomial.C a) * kronK d n q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial e c =>
    rw [Polynomial.C_mul_monomial, kronK_monomial, kronK_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]

/-- `kronS` commutes with the map induced by a ring homomorphism `φ` on coefficients. -/
theorem kronS_map {k' : Type*} [CommRing k'] (φ : k →+* k') (u : (MvPolynomial (Fin n) k)[X]) :
    kronS d n (u.map (MvPolynomial.map φ)) = (kronS d n u).map φ := by
  have : (kronS d n).comp (Polynomial.mapRingHom (MvPolynomial.map φ)) =
      (Polynomial.mapRingHom φ).comp (kronS d n) := by
    ext <;> simp [kronS]
  exact congrArg (fun F => F u) this

/-- `kronK` commutes with the map induced by a ring homomorphism `φ` on coefficients. -/
theorem kronK_map {k' : Type*} [CommRing k'] (φ : k →+* k') (q : k[X]) :
    kronK d n (q.map φ) = (kronK d n q).map (MvPolynomial.map φ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq, Polynomial.map_add]
  | monomial e c =>
    rw [Polynomial.map_monomial, kronK_monomial, kronK_monomial, Polynomial.map_monomial,
      MvPolynomial.map_monomial]

/-- `kronBnd d n` is preserved by the map induced by a ring homomorphism on coefficients. -/
theorem kronBnd_map {k' : Type*} [CommRing k'] (φ : k →+* k') {u : (MvPolynomial (Fin n) k)[X]}
    (hu : kronBnd d n u) : kronBnd d n (u.map (MvPolynomial.map φ)) := by
  intro i j
  rw [Polynomial.coeff_map]
  refine lt_of_le_of_lt ?_ (hu i j)
  rw [MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def]
  exact Multiset.count_le_of_le _ MvPolynomial.degrees_map_le

/-- `kronBnd d n` is preserved by multiplication by a constant. -/
theorem kronBnd_C_mul (a : k) {u : (MvPolynomial (Fin n) k)[X]} (hu : kronBnd d n u) :
    kronBnd d n (C (MvPolynomial.C a) * u) := by
  intro i j
  rw [Polynomial.coeff_C_mul]
  exact lt_of_le_of_lt (MvPolynomial.degreeOf_C_mul_le _ _ _) (hu i j)

/-- `kronS d n u ≠ 0` for every nonzero `u` satisfying `kronBnd d n u`. -/
theorem kronS_ne_zero {u : (MvPolynomial (Fin n) k)[X]} (hu : kronBnd d n u) (h : u ≠ 0) :
    kronS d n u ≠ 0 :=
  fun h' => h (by rw [← kronK_kronS u hu, h', map_zero])

/-- For `0 < d`, over a domain, `kronK d n q` is not a unit when `q` has positive degree. -/
theorem not_isUnit_kronK [IsDomain k] (hd : 0 < d) {q : k[X]} (hq : 0 < q.natDegree) :
    ¬ IsUnit (kronK d n q) := fun h => by
  have := Polynomial.natDegree_eq_zero_of_isUnit (h.map (kronS d n))
  rw [kronS_kronK hd] at this
  omega

/-- The `tⱼ`-degree of each `Y`-coefficient of `u` is at most the `tⱼ`-degree of `u` viewed as a
polynomial in the variables `Y, t₁, …, tₙ` via `optionEquivLeft`. -/
theorem kron_degreeOf_coeff_le (u : (MvPolynomial (Fin n) k)[X]) (i : ℕ) (j : Fin n) :
    MvPolynomial.degreeOf j (u.coeff i) ≤
      MvPolynomial.degreeOf (some j) ((MvPolynomial.optionEquivLeft k (Fin n)).symm u) := by
  set p := (MvPolynomial.optionEquivLeft k (Fin n)).symm u with hp
  have hu : u = MvPolynomial.optionEquivLeft k (Fin n) p := by simp [hp]
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hm' : m.optionElim i ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.optionEquivLeft_coeff_coeff, ← hu]
    exact MvPolynomial.mem_support_iff.mp hm
  simpa using MvPolynomial.monomial_le_degreeOf (some j) hm'

/-- If `kronBnd d n u` and `0 < d`, then the `tⱼ`-degree of `u`, viewed as a polynomial in the
variables `Y, t₁, …, tₙ` via `optionEquivLeft`, is `< d`. -/
theorem kron_degreeOf_lt (hd : 0 < d) (u : (MvPolynomial (Fin n) k)[X]) (hu : kronBnd d n u)
    (j : Fin n) :
    MvPolynomial.degreeOf (some j) ((MvPolynomial.optionEquivLeft k (Fin n)).symm u) < d := by
  set p := (MvPolynomial.optionEquivLeft k (Fin n)).symm u with hp
  have hu' : u = MvPolynomial.optionEquivLeft k (Fin n) p := by simp [hp]
  rw [MvPolynomial.degreeOf_lt_iff hd]
  intro m hm
  have hm' : m.some ∈ (u.coeff (m none)).support := by
    rw [MvPolynomial.mem_support_iff, hu', MvPolynomial.optionEquivLeft_coeff_some_coeff_none]
    exact MvPolynomial.mem_support_iff.mp hm
  simpa using lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf j hm') (hu _ j)

/-- Over a domain, a factor `u` of `w = u * v` with `v ≠ 0` satisfies `kronBnd d n` whenever `w`
does. -/
theorem kronBnd_of_mul [IsDomain k] (hd : 0 < d) {u v w : (MvPolynomial (Fin n) k)[X]}
    (hw : kronBnd d n w) (huv : u * v = w) (hv : v ≠ 0) : kronBnd d n u := by
  by_cases hu : u = 0
  · subst hu
    intro i j
    simpa using hd
  intro i j
  refine lt_of_le_of_lt (kron_degreeOf_coeff_le u i j) ?_
  have hw' := kron_degreeOf_lt hd w hw j
  rw [← huv, map_mul, MvPolynomial.degreeOf_mul_eq] at hw'
  · omega
  · simpa using hu
  · simpa using hv

end Kron


/-! ### Avoiding finitely many zeros of `ℚ[X]` -/

section Witness

variable {d n : ℕ}

/-- If each of finitely many properties `P i` holds at every `b` off the zeros of some nonzero
`γᵢ ∈ ℚ[X]`, then all of them hold at every `b` off the zeros of a single nonzero `γ`. -/
theorem kron_witness_finset {ι : Type*} (s : Finset ι) (P : ι → ℚ → Prop)
    (h : ∀ i ∈ s, ∃ γ : ℚ[X], γ ≠ 0 ∧ ∀ b : ℚ, γ.eval b ≠ 0 → P i b) :
    ∃ γ : ℚ[X], γ ≠ 0 ∧ ∀ b : ℚ, γ.eval b ≠ 0 → ∀ i ∈ s, P i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨γ₁, hγ₁, hb₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨γ₂, hγ₂, hb₂⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨γ₁ * γ₂, mul_ne_zero hγ₁ hγ₂, fun b hb i hi => ?_⟩
    rw [eval_mul, mul_ne_zero_iff] at hb
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hb₁ b hb.1
    · exact hb₂ b hb.2 i hi

/-- A nonzero `r ∈ ℚ[X][t₁,…,tₙ]` stays nonzero under `X ↦ b` for every `b` off the zeros of
some nonzero `γ ∈ ℚ[X]`. -/
theorem kron_witness_mv (r : MvPolynomial (Fin n) ℚ[X]) (hr : r ≠ 0) :
    ∃ γ : ℚ[X], γ ≠ 0 ∧ ∀ b : ℚ, γ.eval b ≠ 0 → MvPolynomial.map (evalRingHom b) r ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr
  refine ⟨r.coeff m, hm, fun b hb h => hb ?_⟩
  simpa [MvPolynomial.coeff_map] using congrArg (fun p => p.coeff m) h

/-- A nonzero `q ∈ ℚ[X][t₁,…,tₙ][Y]` stays nonzero and keeps its `Y`-degree under `X ↦ b` for
every `b` off the zeros of some nonzero `γ ∈ ℚ[X]`. -/
theorem kron_witness_lead (q : (MvPolynomial (Fin n) ℚ[X])[X]) (hq : q ≠ 0) :
    ∃ γ : ℚ[X], γ ≠ 0 ∧ ∀ b : ℚ, γ.eval b ≠ 0 →
      (q.map (MvPolynomial.map (evalRingHom b))).natDegree = q.natDegree ∧
      q.map (MvPolynomial.map (evalRingHom b)) ≠ 0 := by
  obtain ⟨γ, hγ, hb⟩ := kron_witness_mv q.leadingCoeff (leadingCoeff_ne_zero.mpr hq)
  refine ⟨γ, hγ, fun b hb' => ⟨natDegree_map_of_leadingCoeff_ne_zero _ (hb b hb'), fun h => ?_⟩⟩
  apply hb b hb'
  simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff q.natDegree) h

/-- If `q ∈ ℚ[X][t₁,…,tₙ][Y]` fails `kronBnd d n`, then so does its image under `X ↦ b` for every
`b` off the zeros of some nonzero `γ ∈ ℚ[X]`. -/
theorem kron_witness_unbnd (hd : 0 < d) (q : (MvPolynomial (Fin n) ℚ[X])[X])
    (hq : ¬ kronBnd d n q) :
    ∃ γ : ℚ[X], γ ≠ 0 ∧ ∀ b : ℚ, γ.eval b ≠ 0 →
      ¬ kronBnd d n (q.map (MvPolynomial.map (evalRingHom b))) := by
  simp only [kronBnd, not_forall, MvPolynomial.degreeOf_lt_iff hd, not_lt] at hq
  obtain ⟨i, j, m, hm, hmj⟩ := hq
  refine ⟨(q.coeff i).coeff m, MvPolynomial.mem_support_iff.mp hm, fun b hb h => ?_⟩
  have h2 : m ∈ ((q.map (MvPolynomial.map (evalRingHom b))).coeff i).support := by
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_map, MvPolynomial.coeff_map]
    simpa using hb
  exact absurd ((MvPolynomial.degreeOf_lt_iff hd).mp (h i j) m h2) (not_lt.mpr hmj)

/-- Multisets related elementwise by `Associated` have associated products. -/
theorem kron_rel_prod {M : Type*} [CommMonoid M] {s t : Multiset M}
    (h : Multiset.Rel Associated s t) : Associated s.prod t.prod := by
  rw [Associates.rel_associated_iff_map_eq_map] at h
  rw [← Associates.mk_eq_mk_iff_associated, ← Associates.prod_mk, ← Associates.prod_mk, h]

/-- A nonempty product of irreducible elements of `ℚ[X][Y]` of positive `Y`-degree has positive
`Y`-degree. -/
theorem kron_natDegree_prod_pos (M : Multiset ℚ[X][X])
    (hM : ∀ g ∈ M, Irreducible g ∧ 0 < g.natDegree) (h0 : M ≠ 0) : 0 < M.prod.natDegree := by
  have h0' : (0 : ℚ[X][X]) ∉ M := fun h => (hM 0 h).1.ne_zero rfl
  rw [Polynomial.natDegree_multiset_prod _ h0']
  obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero h0
  exact lt_of_lt_of_le (hM g hg).2 (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hg))

/-- A nonzero `q ∈ ℚ[X][Y]` is a nonzero constant times a product of irreducible elements of
positive `Y`-degree. -/
theorem exists_eq_C_mul_prod_irreducible {q : ℚ[X][X]} (hq : q ≠ 0) :
    ∃ (c : ℚ[X]) (F : Multiset ℚ[X][X]), c ≠ 0 ∧ (∀ g ∈ F, Irreducible g ∧ 0 < g.natDegree) ∧
      q = C c * F.prod := by
  classical
  obtain ⟨F, hFirr, w, hw⟩ : ∃ F : Multiset ℚ[X][X], (∀ g ∈ F, Irreducible g) ∧
      ∃ w : (ℚ[X][X])ˣ, F.prod * w = q :=
    ⟨_, fun g hg => UniqueFactorizationMonoid.irreducible_of_factor g hg,
      UniqueFactorizationMonoid.factors_prod hq⟩
  obtain ⟨F0, Fp, h0, hp, hsplit⟩ : ∃ F0 Fp : Multiset ℚ[X][X],
      (∀ g ∈ F0, g.natDegree = 0) ∧ (∀ g ∈ Fp, Irreducible g ∧ 0 < g.natDegree) ∧
      F0 + Fp = F := by
    refine ⟨F.filter (fun g => ¬ 0 < g.natDegree), F.filter (fun g => 0 < g.natDegree),
      fun g hg => ?_, fun g hg => ?_, ?_⟩
    · have := (Multiset.mem_filter.mp hg).2
      omega
    · exact ⟨hFirr g (Multiset.mem_filter.mp hg).1, (Multiset.mem_filter.mp hg).2⟩
    · rw [add_comm]
      exact Multiset.filter_add_not _ _
  have hC0deg : (F0.prod * (w : ℚ[X][X])).natDegree = 0 := by
    have h1 : F0.prod.natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (Polynomial.natDegree_multiset_prod_le _).trans (le_of_eq ?_)
      apply Multiset.sum_eq_zero
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
      exact h0 g hg
    apply Nat.eq_zero_of_le_zero
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [h1, Polynomial.natDegree_eq_zero_of_isUnit w.isUnit]
  obtain ⟨c, hc⟩ : ∃ c : ℚ[X], F0.prod * (w : ℚ[X][X]) = C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hC0deg⟩
  have hqc : q = C c * Fp.prod := by
    rw [← hw, ← hsplit, Multiset.prod_add, ← hc]
    ring
  refine ⟨c, Fp, fun h => hq ?_, hp, hqc⟩
  rw [hqc, h]
  simp

/-- In a unique factorization monoid, if `p * q` is associated to a product of irreducible
elements `φ t` (`t ∈ F`), then `F` splits as `I + J` with `p` associated to the product over `I`
and `q` to the product over `J`. -/
theorem exists_split_of_mul_associated {R ι : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {φ : ι → R} {F : Multiset ι}
    (hF : ∀ t ∈ F, Irreducible (φ t)) {p q : R} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : Associated (p * q) (F.map φ).prod) :
    ∃ I J, F = I + J ∧ Associated p (I.map φ).prod ∧ Associated q (J.map φ).prod := by
  classical
  have hrel : Multiset.Rel Associated
      (UniqueFactorizationMonoid.factors p + UniqueFactorizationMonoid.factors q) (F.map φ) := by
    refine UniqueFactorizationMonoid.factors_unique (fun x hx => ?_) (fun x hx => ?_) ?_
    · rcases Multiset.mem_add.mp hx with hx | hx <;>
        exact UniqueFactorizationMonoid.irreducible_of_factor x hx
    · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
      exact hF t ht
    · rw [Multiset.prod_add]
      exact ((UniqueFactorizationMonoid.factors_prod hp).mul_mul
        (UniqueFactorizationMonoid.factors_prod hq)).trans h
  rw [Multiset.rel_map_right, Multiset.rel_add_left] at hrel
  obtain ⟨I, J, hUI, hVJ, hIJ⟩ := hrel
  exact ⟨I, J, hIJ, (UniqueFactorizationMonoid.factors_prod hp).symm.trans
      (kron_rel_prod (Multiset.rel_map_right.mpr hUI)),
    (UniqueFactorizationMonoid.factors_prod hq).symm.trans
      (kron_rel_prod (Multiset.rel_map_right.mpr hVJ))⟩

/-- If `u ∈ ℚ[t₁,…,tₙ][Y]` satisfies `kronBnd d n u` and `kronS u` is associated to the image of
`q ∈ ℚ[X][Y]` under `X ↦ b`, then `u` is a nonzero constant multiple of the image of `kronK q`
under `X ↦ b`. -/
theorem kron_pullback (hd : 0 < d) (b : ℚ) {u : (MvPolynomial (Fin n) ℚ)[X]}
    (hu : kronBnd d n u) {q : ℚ[X][X]}
    (h : Associated (kronS d n u) (q.map (evalRingHom b))) :
    ∃ l : ℚ, l ≠ 0 ∧
      u = C (MvPolynomial.C l) * (kronK d n q).map (MvPolynomial.map (evalRingHom b)) := by
  obtain ⟨w, hw⟩ := h.symm
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨r, hr.ne_zero, ?_⟩
  rw [← kronK_kronS u hu, ← hw, ← hrw, mul_comm, kronK_C_mul, kronK_map]

/-- If `f` is irreducible with `kronBnd d n f` and `kronS f = c q₁ q₂` with `q₁, q₂` of positive
degree, then `c kronK q₁ kronK q₂` fails `kronBnd d n`. -/
theorem kron_not_bnd_of_split (hd : 0 < d) {f : (MvPolynomial (Fin n) ℚ[X])[X]}
    (hf : Irreducible f) (hB : kronBnd d n f) {c : ℚ[X]} {q₁ q₂ : ℚ[X][X]}
    (h₁ : 0 < q₁.natDegree) (h₂ : 0 < q₂.natDegree) (hf₁₂ : kronS d n f = C c * (q₁ * q₂)) :
    ¬ kronBnd d n (C (MvPolynomial.C c) * kronK d n q₁ * kronK d n q₂) := by
  intro h
  have hSC : kronS d n (C (MvPolynomial.C c)) = C c := by simp [kronS]
  have hSQ : kronS d n (C (MvPolynomial.C c) * kronK d n q₁ * kronK d n q₂) = kronS d n f := by
    rw [map_mul, map_mul, kronS_kronK hd, kronS_kronK hd, hSC, hf₁₂, mul_assoc]
  have hQf := kronK_kronS _ h
  rw [hSQ, kronK_kronS f hB] at hQf
  rcases hf.isUnit_or_isUnit hQf with h | h
  · exact not_isUnit_kronK hd h₁ (isUnit_of_mul_isUnit_right h)
  · exact not_isUnit_kronK hd h₂ h

/-- If `u = C l * x` for a nonzero constant `l`, then `x = C l⁻¹ * u`. -/
theorem eq_C_inv_mul_of_eq_C_mul {K σ : Type*} [Field K] {l : K} (hl : l ≠ 0)
    {u x : (MvPolynomial σ K)[X]} (h : u = C (MvPolynomial.C l) * x) :
    x = C (MvPolynomial.C l⁻¹) * u := by
  rw [h, ← mul_assoc, ← Polynomial.C_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hl,
    MvPolynomial.C_1, Polynomial.C_1, one_mul]

/-- Let `kronS f = c ∏ Fp` with `kronBnd d n f`, and let `b` keep `c` and the image of `f`
nonzero and every element of `Fp` irreducible. If every nontrivial split `I ≤ Fp` makes
`c kronK (∏ I) kronK (∏ (Fp - I))` fail `kronBnd d n` at `b`, then every factorization of the
image of `f` at `b` has a unit factor. -/
theorem kron_isUnit_or_isUnit_map (hd : 0 < d) {f : (MvPolynomial (Fin n) ℚ[X])[X]}
    (hB : kronBnd d n f) {c : ℚ[X]} {Fp : Multiset ℚ[X][X]} (hSf : kronS d n f = C c * Fp.prod)
    {b : ℚ} (hcb : c.eval b ≠ 0) (hT : ∀ t ∈ Fp, Irreducible (t.map (evalRingHom b)))
    (hbad : ∀ I ≤ Fp, I ≠ 0 → I ≠ Fp → ¬ kronBnd d n
      ((C (MvPolynomial.C c) * kronK d n I.prod * kronK d n (Fp - I).prod).map
        (MvPolynomial.map (evalRingHom b))))
    (hfb0 : f.map (MvPolynomial.map (evalRingHom b)) ≠ 0) {u v : (MvPolynomial (Fin n) ℚ)[X]}
    (huv : f.map (MvPolynomial.map (evalRingHom b)) = u * v) : IsUnit u ∨ IsUnit v := by
  by_contra hcon
  rw [not_or] at hcon
  have hu0 : u ≠ 0 := fun h => hfb0 (by rw [huv, h, zero_mul])
  have hv0 : v ≠ 0 := fun h => hfb0 (by rw [huv, h, mul_zero])
  have hBfb := kronBnd_map (evalRingHom b) hB
  have hBu := kronBnd_of_mul hd hBfb huv.symm hv0
  have hBv := kronBnd_of_mul hd hBfb ((mul_comm v u).trans huv.symm) hu0
  have hSfb : kronS d n u * kronS d n v =
      C (eval b c) * (Fp.map (Polynomial.map (evalRingHom b))).prod := by
    rw [← map_mul, ← huv, kronS_map, hSf, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_multiset_prod]
    rfl
  obtain ⟨I, J, hIJ, hSuI, hSvJ⟩ := exists_split_of_mul_associated
    (φ := Polynomial.map (evalRingHom b)) hT (kronS_ne_zero hBu hu0) (kronS_ne_zero hBv hv0)
    (by
      rw [hSfb]
      exact associated_unit_mul_left _ _ (Polynomial.isUnit_C.mpr (Ne.isUnit hcb)))
  obtain ⟨l, hl, hul⟩ := kron_pullback hd b hBu (q := I.prod)
    (by rwa [Polynomial.map_multiset_prod])
  obtain ⟨l', hl', hvl⟩ := kron_pullback hd b hBv (q := J.prod)
    (by rwa [Polynomial.map_multiset_prod])
  have hI0 : I ≠ 0 := by
    rintro rfl
    apply hcon.1
    rw [hul, Multiset.prod_zero, kronK_one, Polynomial.map_one, mul_one]
    exact Polynomial.isUnit_C.mpr ((Ne.isUnit hl).map MvPolynomial.C)
  have hJ0 : J ≠ 0 := by
    rintro rfl
    apply hcon.2
    rw [hvl, Multiset.prod_zero, kronK_one, Polynomial.map_one, mul_one]
    exact Polynomial.isUnit_C.mpr ((Ne.isUnit hl').map MvPolynomial.C)
  have hIFp : I ≠ Fp := fun h => hJ0 <| by
    rw [hIJ] at h
    simpa using h
  have hJ : Fp - I = J := by rw [hIJ, add_tsub_cancel_left]
  refine hbad I (le_of_le_of_eq (Multiset.le_add_right I J) hIJ.symm) hI0 hIFp ?_
  have hI' := eq_C_inv_mul_of_eq_C_mul hl hul
  have hJ' := eq_C_inv_mul_of_eq_C_mul hl' hvl
  have h3 : (C (MvPolynomial.C c) * kronK d n I.prod * kronK d n J.prod).map
      (MvPolynomial.map (evalRingHom b)) =
      C (MvPolynomial.C (eval b c * l⁻¹ * l'⁻¹)) * f.map (MvPolynomial.map (evalRingHom b)) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, hI', hJ', huv, Polynomial.map_C,
      MvPolynomial.map_C]
    simp only [MvPolynomial.C_mul, Polynomial.C_mul, coe_evalRingHom]
    ring
  rw [hJ, h3]
  exact kronBnd_C_mul _ hBfb

end Witness

/-! ### One irreducible polynomial -/

/-- Let `f ∈ ℚ[X][t₁,…,tₙ][Y]` be irreducible of positive `Y`-degree with `kronBnd d n f`. There
are a finite set `T` of irreducible elements of `ℚ[X][Y]` of positive `Y`-degree and a nonzero
`γ ∈ ℚ[X]` such that, for every `b` with `γ(b) ≠ 0` at which every `t ∈ T` stays irreducible
under `X ↦ b`, the image of `f` under `X ↦ b` is irreducible of positive `Y`-degree. -/
theorem kron_one {d n : ℕ} (hd : 0 < d) (f : (MvPolynomial (Fin n) ℚ[X])[X]) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (hB : kronBnd d n f) :
    ∃ (T : Finset ℚ[X][X]) (γ : ℚ[X]), γ ≠ 0 ∧ (∀ t ∈ T, Irreducible t ∧ 0 < t.natDegree) ∧
      ∀ b : ℚ, γ.eval b ≠ 0 → (∀ t ∈ T, Irreducible (t.map (evalRingHom b))) →
        Irreducible (f.map (MvPolynomial.map (evalRingHom b))) ∧
        0 < (f.map (MvPolynomial.map (evalRingHom b))).natDegree := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  obtain ⟨c, Fp, hc0, hp, hSfeq⟩ := exists_eq_C_mul_prod_irreducible (kronS_ne_zero hB hf0)
  have hbad : ∀ I ∈ Fp.powerset.toFinset, ∃ γ : ℚ[X], γ ≠ 0 ∧ ∀ b : ℚ, γ.eval b ≠ 0 →
      (I ≠ 0 → I ≠ Fp → ¬ kronBnd d n ((C (MvPolynomial.C c) * kronK d n I.prod *
        kronK d n (Fp - I).prod).map (MvPolynomial.map (evalRingHom b)))) := by
    intro I hI
    by_cases hI0 : I ≠ 0 ∧ I ≠ Fp
    · have hIle : I ≤ Fp := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hI)
      have hJ0 : Fp - I ≠ 0 := fun h => hI0.2 (le_antisymm hIle (tsub_eq_zero_iff_le.mp h))
      obtain ⟨γ, hγ, hγb⟩ := kron_witness_unbnd hd _ <| kron_not_bnd_of_split hd hf hB
        (kron_natDegree_prod_pos I (fun g hg => hp g (Multiset.mem_of_le hIle hg)) hI0.1)
        (kron_natDegree_prod_pos (Fp - I)
          (fun g hg => hp g (Multiset.mem_of_le (Multiset.sub_le_self _ _) hg)) hJ0)
        (by rw [hSfeq, ← Multiset.prod_add, add_tsub_cancel_of_le hIle])
      exact ⟨γ, hγ, fun b hb _ _ => hγb b hb⟩
    · exact ⟨1, one_ne_zero, fun b _ h1 h2 => absurd ⟨h1, h2⟩ hI0⟩
  obtain ⟨γs, hγs, hγsb⟩ := kron_witness_finset _ _ hbad
  obtain ⟨γl, hγl, hγlb⟩ := kron_witness_lead f hf0
  refine ⟨Fp.toFinset, c * γl * γs, mul_ne_zero (mul_ne_zero hc0 hγl) hγs,
    fun t ht => hp t (Multiset.mem_toFinset.mp ht), fun b hb hT => ?_⟩
  simp only [eval_mul, mul_ne_zero_iff] at hb
  obtain ⟨hdegb, hfb0⟩ := hγlb b hb.1.2
  refine ⟨⟨fun hu => ?_, fun u v huv => kron_isUnit_or_isUnit_map hd hB hSfeq hb.1.1
    (fun t ht => hT t (Multiset.mem_toFinset.mpr ht))
    (fun I hI => hγsb b hb.2 I (Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hI)))
    hfb0 huv⟩, by rwa [hdegb]⟩
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega


/-! ### All polynomials at once, and the change of coordinates -/

/-- Assuming `TwoVar`, finitely many irreducible `p ∈ ℚ[X][t₁,…,tₙ][Y]` of positive `Y`-degree
and a nonzero `g` admit a common `b ∈ ℚ` such that under `X ↦ b` the image of `g` is nonzero
and every image of `p` is irreducible of positive `Y`-degree. -/
theorem kron_step_aux (hA : TwoVar) (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℚ[X])[X])
    (g : (MvPolynomial (Fin n) ℚ[X])[X]) (hg : g ≠ 0)
    (hP : ∀ p ∈ P, Irreducible p ∧ 0 < p.natDegree) :
    ∃ b : ℚ, g.map (MvPolynomial.map (evalRingHom b)) ≠ 0 ∧ ∀ p ∈ P,
      Irreducible (p.map (MvPolynomial.map (evalRingHom b))) ∧
      0 < (p.map (MvPolynomial.map (evalRingHom b))).natDegree := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ P, ∀ i, ∀ j : Fin n,
      MvPolynomial.degreeOf j (p.coeff i) ≤ N := by
    refine ⟨P.sup fun p => p.support.sup fun i =>
      (Finset.univ : Finset (Fin n)).sup fun j => MvPolynomial.degreeOf j (p.coeff i),
      fun p hp i j => ?_⟩
    by_cases hi : i ∈ p.support
    · refine le_trans ?_ (Finset.le_sup (f := fun p => p.support.sup fun i =>
        (Finset.univ : Finset (Fin n)).sup fun j => MvPolynomial.degreeOf j (p.coeff i)) hp)
      refine le_trans ?_ (Finset.le_sup (f := fun i =>
        (Finset.univ : Finset (Fin n)).sup fun j => MvPolynomial.degreeOf j (p.coeff i)) hi)
      exact Finset.le_sup (f := fun j => MvPolynomial.degreeOf j (p.coeff i)) (Finset.mem_univ j)
    · rw [Polynomial.notMem_support_iff.mp hi, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  have hBnd : ∀ p ∈ P, kronBnd (N + 1) n p := fun p hp i j => Nat.lt_succ_of_le (hN p hp i j)
  choose! T γ hγ hT hTb using fun p (hp : p ∈ P) =>
    kron_one N.succ_pos p (hP p hp).1 (hP p hp).2 (hBnd p hp)
  obtain ⟨γg, hγg, hγgb⟩ := kron_witness_lead g hg
  obtain ⟨γP, hγP, hγPb⟩ := kron_witness_finset P (fun p b => (γ p).eval b ≠ 0)
    (fun p hp => ⟨γ p, hγ p hp, fun b hb => hb⟩)
  obtain ⟨b, hb, hirr⟩ := hA (P.biUnion T) (γg * γP) (mul_ne_zero hγg hγP) (by
    intro t ht
    obtain ⟨p, hp, ht⟩ := Finset.mem_biUnion.mp ht
    exact hT p hp t ht)
  rw [eval_mul, mul_ne_zero_iff] at hb
  exact ⟨b, (hγgb b hb.1).2, fun p hp => hTb p hp b (hγPb b hb.2 p hp)
    (fun t ht => hirr t (Finset.mem_biUnion.mpr ⟨p, hp, ht⟩))⟩

/-- `ℚ[t₀,…,tₙ] ≃ (ℚ[t₀])[t₁,…,tₙ]`. -/
noncomputable def kronPhi (n : ℕ) : MvPolynomial (Fin (n + 1)) ℚ ≃+* MvPolynomial (Fin n) ℚ[X] :=
  ((MvPolynomial.renameEquiv ℚ (_root_.finSuccEquiv n)).trans
    (MvPolynomial.optionEquivRight ℚ (Fin n))).toRingEquiv

/-- Under `kronPhi n`, specializing the coefficient variable `t₀ ↦ b` is `spec0 b`. -/
theorem kronPhi_spec0 (n : ℕ) (b : ℚ) :
    (MvPolynomial.map (evalRingHom b)).comp (kronPhi n).toRingHom = (spec0 b).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [kronPhi, spec0]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [kronPhi, spec0]

/-- On `ℚ[t₀,…,tₙ][Y]`, transporting along `kronPhi n` and then specializing `t₀ ↦ b` on
coefficients is the coefficientwise map `spec0 b`. -/
theorem kron_map_spec0 {n : ℕ} (b : ℚ) (p : (MvPolynomial (Fin (n + 1)) ℚ)[X]) :
    (p.map (kronPhi n).toRingHom).map (MvPolynomial.map (evalRingHom b)) =
      p.map (spec0 b).toRingHom := by
  rw [Polynomial.map_map, kronPhi_spec0]

/-- Assuming `TwoVar`, finitely many irreducible `p ∈ ℚ[t₀,…,tₙ][Y]` of positive `Y`-degree and
a nonzero `g` admit a common `b ∈ ℚ` such that under `spec0 b` the image of `g` is nonzero and
every image of `p` is irreducible of positive `Y`-degree. -/
theorem kronecker_step (hA : TwoVar) (n : ℕ) (P : Finset (MvPolynomial (Fin (n + 1)) ℚ)[X])
    (g : (MvPolynomial (Fin (n + 1)) ℚ)[X]) (hg : g ≠ 0)
    (hP : ∀ p ∈ P, Irreducible p ∧ 0 < p.natDegree) :
    ∃ b : ℚ, g.map (spec0 b).toRingHom ≠ 0 ∧ ∀ p ∈ P,
      Irreducible (p.map (spec0 b).toRingHom) ∧ 0 < (p.map (spec0 b).toRingHom).natDegree := by
  classical
  have hinj : Function.Injective (kronPhi n).toRingHom := (kronPhi n).injective
  obtain ⟨b, hgb, hPb⟩ := kron_step_aux hA n (P.image (Polynomial.map (kronPhi n).toRingHom))
    (g.map (kronPhi n).toRingHom) ((Polynomial.map_ne_zero_iff hinj).mpr hg) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨?_, ?_⟩
      · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (kronPhi n)).toMulEquiv).mpr
          (hP p hp).1
      · rw [Polynomial.natDegree_map_eq_of_injective hinj]; exact (hP p hp).2)
  refine ⟨b, ?_, fun p hp => ?_⟩
  · rwa [← kron_map_spec0]
  · rw [← kron_map_spec0]
    exact hPb _ (Finset.mem_image_of_mem _ hp)

end BlockCountsUnitEquation.HIT
