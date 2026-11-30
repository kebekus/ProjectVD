/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import VD.GammaZeta.SmallArcs
public import VD.GammaZeta.ZetaCharacteristic

/-!
# The Finite Values of the Riemann Zeta Function — Gamma/Zeta work package G

See `VD/GammaZeta/PLAN-GammaZeta.md`, §9.

Mathlib target: `Mathlib/Analysis/Complex/ValueDistribution/RiemannZeta.lean`, the file of
package E. Dependencies: packages D, E and F.

Planned results (`a : ℂ`):

- G1, `exists_le_norm_riemannZeta_sub_of_le_re`, `exists_one_le_norm_riemannZeta_sub_of_re_le`:
  far to the right, and far to the left away from the real axis, `ζ` stays away from `a`.
- G2, `volume_setOf_abs_cos_lt_le`, `volume_setOf_abs_sin_lt_le`: the set of angles `θ` with
  `|cos θ| < ε`, respectively `|sin θ| < ε`, has measure at most `2 * π * ε`.
- T12, `ValueDistribution.isBigO_proximity_riemannZeta_coe`: `m(r, ζ, a) = O(r)`;
  `ValueDistribution.isBigO_logCounting_riemannZeta_coe_sub`:
  `N(r, ζ, a) = r * log r / π + O(r)`, for all radii and without exceptional set.
- T13, `ValueDistribution.deficiency_riemannZeta_coe`: no finite value of `ζ` is deficient.
-/
