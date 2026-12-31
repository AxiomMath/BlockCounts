/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iterated logarithms and the scales `L_j`

`iteratedLog j x` is `log (log (⋯ (log x)))` with `j` logarithms. The scale `L_j` of Report 3 is
the `j`-fold natural logarithm, "extended by `1` for small `n` where the formula is undefined or
nonpositive": `scaleL j n` is `iteratedLog j n` when every iterate `iteratedLog i n`, `i ≤ j`, is
positive (so each logarithm is taken of a positive number and the value is positive), and `1`
otherwise. This one convention is used everywhere.
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- The `j`-fold natural logarithm `log (log (⋯ (log x)))`. -/
noncomputable def iteratedLog : ℕ → ℝ → ℝ
  | 0, x => x
  | j + 1, x => Real.log (iteratedLog j x)

open Classical in
/-- The scale `L_j`: the `j`-fold logarithm of `n` where all iterates are positive, else `1`. -/
noncomputable def scaleL (j n : ℕ) : ℝ :=
  if ∀ i ≤ j, 0 < iteratedLog i n then iteratedLog j n else 1

end BlockCountsUnitEquation
