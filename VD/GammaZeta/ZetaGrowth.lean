/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import VD.GammaZeta.GammaBounds

/-!
# Growth of the Riemann Zeta Function — Gamma/Zeta work package D

See `VD/GammaZeta/PLAN-GammaZeta.md`, §6.

Mathlib targets: `Mathlib/Analysis/MellinTransform.lean` and
`Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean` for D1, a new file
`Mathlib/NumberTheory/LSeries/RiemannZetaBounds.lean` for the rest. Dependencies: package A.

Planned results:

- D1, `norm_mellin_le`, `WeakFEPair.exists_norm_Λ₀_le`, `exists_norm_completedRiemannZeta₀_le`:
  Mellin transforms, and hence the entire functions `Λ₀` of functional equation pairs, are
  bounded in closed vertical strips.
- D2, `norm_riemannZeta_sub_one_le` and `le_norm_riemannZeta_sub_one`:
  `2 ^ (-re s) / 2 ≤ ‖ζ s - 1‖ ≤ 3 * 2 ^ (-re s)`, the upper bound for `2 ≤ re s`, the lower
  bound for `5 ≤ re s`.
- D3 = T6, `exists_posLog_norm_riemannZeta_le`: the growth bound
  `log⁺ ‖ζ s‖ ≤ max (-re s) 0 * log ‖s‖ + A * ‖s‖` for `3 ≤ ‖s‖`.
- D4 = T7, `rpow_mul_Gamma_mul_min_le_norm_riemannZeta`: the lower bound
  `(2 * π) ^ re s * Γ (1 - re s) * min 1 |im s| ≤ 28 * ‖ζ s‖` for `re s ≤ -1`.
- D5, `tendsto_rpow_neg_mul_Gamma_one_add`: `(2 * π) ^ (-x) * Γ (1 + x)` tends to infinity.
-/
