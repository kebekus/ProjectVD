/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log

/-!
# Two Circle Averages and the Characteristic of `exp` — Gamma/Zeta work package B

See `VD/GammaZeta/PLAN-GammaZeta.md`, §4.

Mathlib targets: `Mathlib/MeasureTheory/Integral/CircleAverage.lean` for the averages, a file in
`Mathlib/Analysis/Complex/ValueDistribution/` for the exponential function. No dependencies
within the project.

Planned results:

- `Real.circleAverage_max_re_zero`, `Real.circleAverage_max_neg_re_zero`: the circle averages of
  `max (re z) 0` and of `max (-re z) 0` over the circle of radius `r` equal `|r| / π`.
- `Real.circleAverage_log_abs_im`: the circle average of `log |im z|` equals `log |r| - log 2`.
- T3, `ValueDistribution.characteristic_exp_top`: `T(r, exp) = |r| / π`.
-/
