/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Meromorphic.Complex
public import VD.GammaZeta.CircleAverageHalfPlane
public import VD.GammaZeta.GammaBounds
public import VD.SMT.Deficiency

/-!
# The Nevanlinna Functions of the Gamma Function — Gamma/Zeta work package C

See `VD/GammaZeta/PLAN-GammaZeta.md`, §5.

Mathlib target: new file `Mathlib/Analysis/Complex/ValueDistribution/Gamma.lean`; the
deficiencies after the defect relation is upstream. Dependencies: packages A and B, and
`VD/SMT/Deficiency.lean`.

Planned results (namespace `ValueDistribution`):

- `logCounting_Gamma_zero`: `N(r, Γ, 0) = 0`.
- T4, `characteristic_Gamma_top_eq_proximity_zero`: `T(r, Γ) = m(r, Γ, 0)` for `r ≠ 0`;
  `le_proximity_Gamma_top` and `characteristic_Gamma_top_le`:
  `r * log r / π - 4 * r ≤ m(r, Γ) ≤ T(r, Γ) ≤ r * log r / π + 5 * r + 4` for `1 ≤ r`;
  `logCounting_Gamma_top_le`: `N(r, Γ) ≤ 9 * r + 4`;
  `isBigO_characteristic_Gamma_sub`, `isEquivalent_characteristic_Gamma`: the asymptotic forms.
- T5, `deficiency_Gamma_zero`, `deficiency_Gamma_top`, `deficiency_Gamma_coe`: the values `0`
  and `∞` have deficiency one, all other values have deficiency zero. The defect relation is
  sharp for `Γ`.
-/
