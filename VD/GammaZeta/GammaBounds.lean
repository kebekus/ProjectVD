/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Bounds for the Gamma Function — Gamma/Zeta work package A

See `VD/GammaZeta/PLAN-GammaZeta.md`, §3.

Mathlib target: new file `Mathlib/Analysis/SpecialFunctions/Gamma/Bounds.lean`. No dependencies
within the project.

Planned results (`s : ℂ`, `x y t : ℝ`):

- A1, `Complex.norm_Gamma_le_Gamma_re`: `‖Γ s‖ ≤ Γ (re s)` for `0 < re s`.
- A2, `Real.Gamma_le_rpow_sub_one` and `Real.rpow_sub_one_mul_exp_neg_le_Gamma`:
  `x ^ (x - 1) * exp (-x) ≤ Γ x ≤ x ^ (x - 1)`, the upper bound for `1 ≤ x`.
- A3, `Complex.norm_Gamma_div_Gamma_re_le`: the quotient `‖Γ (x + t * I)‖ / Γ x` is monotone in
  `x > 0`. With `Complex.norm_Gamma_one_half_add_mul_I_sq`, the identity
  `‖Γ (1 / 2 + t * I)‖ ^ 2 = π / cosh (π * t)`, this gives
  `Complex.Gamma_re_le_norm_Gamma_mul_sqrt_cosh`: `Γ (re s) ≤ ‖Γ s‖ * √(cosh (π * im s))` for
  `1 / 2 ≤ re s`.
- A4, `Complex.log_norm_Gamma_le` and `Complex.le_log_norm_Gamma`: the **crude Stirling bound**
  `re s * log ‖s‖ - 4 * ‖s‖ ≤ log ‖Γ s‖ ≤ re s * log ‖s‖` for `1 ≤ re s`.
- A5, `Complex.posLog_norm_inv_Gamma_le`: the growth of the entire function `1 / Γ`,
  `log⁺ ‖(Γ s)⁻¹‖ ≤ max (-re s) 0 * log ‖s‖ + 5 * ‖s‖ + 4` for `1 ≤ ‖s‖`.
-/
