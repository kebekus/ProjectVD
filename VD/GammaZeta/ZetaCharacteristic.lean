/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import VD.GammaZeta.CircleAverageHalfPlane
public import VD.GammaZeta.ZetaGrowth
public import VD.SMT.Deficiency

/-!
# The Nevanlinna Functions of the Riemann Zeta Function — Gamma/Zeta work package E

See `VD/GammaZeta/PLAN-GammaZeta.md`, §7.

Mathlib targets: `Mathlib/Analysis/Meromorphic/Complex.lean` for meromorphy, a new file
`Mathlib/Analysis/Complex/ValueDistribution/RiemannZeta.lean` for the rest. Dependencies:
packages A, B and D, and `VD/SMT/Deficiency.lean`.

Planned results:

- T8, `meromorphic_riemannZeta`, `meromorphicOrderAt_riemannZeta_one`,
  `ValueDistribution.logCounting_riemannZeta_top`: `ζ` is meromorphic with a single, simple pole
  at `1`, so that `N(r, ζ) = log r` for `1 ≤ r`.
- T9, `ValueDistribution.le_proximity_riemannZeta_top`,
  `ValueDistribution.exists_characteristic_riemannZeta_top_le`,
  `ValueDistribution.isBigO_characteristic_riemannZeta_sub`,
  `ValueDistribution.isEquivalent_characteristic_riemannZeta`:
  `T(r, ζ) = r * log r / π + O(r)`. The Riemann–von Mangoldt formula is not used.
- T10, `ValueDistribution.deficiency_riemannZeta_top`: the value `∞` has deficiency one;
  `ValueDistribution.exists_logCounting_riemannZeta_zero_le`: the Jensen bound
  `N(r, ζ, 0) ≤ r * log r / π + O(r)` for the zeros of `ζ`.
-/
