/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.Reduction
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.TwoVar

/-!
# Hilbert's irreducibility theorem over `ℚ`

`hilbertIrreducibility` proves `BlockCountsUnitEquation.HilbertIrreducibility`: Gauss's lemma
reduces it to `HIT.Mv n`, Kronecker's substitution reduces `HIT.Mv n` to the two-variable form
`HIT.TwoVar`, and that is Hilbert's analytic argument (holomorphic roots near a separable fibre,
integrality of the factors of `p(t₀ + 1/N, Y)`, finite differences, van der Waerden).
-/

@[expose] public section

namespace BlockCountsUnitEquation.HIT

/-- **Hilbert's irreducibility theorem over `ℚ`.** -/
theorem hilbertIrreducibility : HilbertIrreducibility :=
  hilbertIrreducibility_of_mv (mv twoVar)

end BlockCountsUnitEquation.HIT
