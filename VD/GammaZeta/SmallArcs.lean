/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
public import VD.LLD.LogDerivEstimates

/-!
# The Lemma on Small Arcs — Gamma/Zeta work package F

See `VD/GammaZeta/PLAN-GammaZeta.md`, §8.

Mathlib target: new file `Mathlib/Analysis/Complex/ValueDistribution/SmallArcs.lean`.
Dependencies: `VD/LLD/LogDerivEstimates.lean`; independent of packages A–E.

Planned results:

- F1, `posLog_norm_le_proximity_add_finsum`: the Poisson–Jensen inequality
  `log⁺ ‖f w‖ ≤ (R + ‖w‖) / (R - ‖w‖) * m(R, f) + Σ_b log (2 * R / ‖w - b‖)`, the sum extending
  over the poles `b` of `f` in the open ball of radius `R`.
- F2, `setIntegral_posLog_div_norm_circleMap_sub_le`: the integral of a logarithmic singularity
  `log⁺ (r / ‖z - b‖)` over a set `E` of angles is at most `|E| * (1 + log (2 * π) + log⁺ |E|⁻¹)`.
- F3 = T11, `ValueDistribution.exists_setIntegral_posLog_norm_le`: the **lemma on small arcs**
  of Edrei and Fuchs. For `k > 1` there is a constant `C` such that for every meromorphic
  function `f`, every `r ≥ 1` and every measurable set `E` of angles,
  `∫_E log⁺ ‖f (r * exp (θ * I))‖ dθ ≤ C * |E| * (1 + log⁺ |E|⁻¹) * T(k * r, f)`.
-/
