/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Two Circle Averages and the Characteristic Function of `exp`

This file computes the circle averages of the positive and negative parts of the real part, and of
the logarithm of the absolute value of the imaginary part, over circles centered at the origin. As
an application, it computes the Nevanlinna characteristic function of the complex exponential.

## Main results

- `Real.circleAverage_max_re_zero`, `Real.circleAverage_max_neg_re_zero`: the circle averages of
  `max (re z) 0` and of `max (-re z) 0` over the circle of radius `r` equal `|r| / π`.
- `Real.circleAverage_log_abs_im`: for `r ≠ 0`, the circle average of `log |im z|` over the circle
  of radius `r` equals `log |r| - log 2`.
- `ValueDistribution.characteristic_exp_top`: the characteristic function of the complex
  exponential is `T(r, exp) = |r| / π`.
-/

@[expose] public section

/- Project context: Gamma/Zeta work package B, see `VD/GammaZeta/PLAN-GammaZeta.md`, §4. -/

open Complex Metric
open scoped Real

namespace Real

/-- The circle average of the positive part of the real part, over the circle of radius `r`
centered at the origin, equals `|r| / π`. -/
theorem circleAverage_max_re_zero (r : ℝ) :
    circleAverage (fun z : ℂ ↦ max z.re 0) 0 r = |r| / π := by
  -- Rotate by `-π / 2`, so that the real part becomes `|r| * sin θ`
  rw [← circleAverage_abs_radius, circleAverage_eq_integral_add (-(π / 2))]
  have h (θ : ℝ) : max (circleMap 0 |r| (θ + -(π / 2))).re 0 = max (|r| * sin θ) 0 := by
    simp only [circleMap, zero_add, re_ofReal_mul, exp_ofReal_mul_I_re, ← sub_eq_add_neg,
      cos_sub_pi_div_two]
  simp_rw [h]
  have hc : Continuous fun θ ↦ max (|r| * sin θ) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun θ ↦ |r| * sin θ) (a := 0) (b := π) fun θ hθ ↦ ?_,
    intervalIntegral.integral_congr (g := fun _ ↦ 0) (a := π) (b := 2 * π) fun θ hθ ↦ ?_]
  · simp only [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi,
      intervalIntegral.integral_zero, add_zero, smul_eq_mul]
    field_simp
    ring
  · rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    have : 0 ≤ sin (θ - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [sin_sub_pi] at this
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg r) (by linarith))
  · rw [Set.uIcc_of_le pi_pos.le] at hθ
    exact max_eq_left (mul_nonneg (abs_nonneg r) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))

/-- The circle average of the negative part of the real part, over the circle of radius `r`
centered at the origin, equals `|r| / π`. -/
theorem circleAverage_max_neg_re_zero (r : ℝ) :
    circleAverage (fun z : ℂ ↦ max (-z.re) 0) 0 r = |r| / π := by
  rw [← abs_neg, ← circleAverage_max_re_zero]
  unfold circleAverage
  congr with θ
  simp [circleMap]

/-- On the circle of radius `|r|` centered at the origin, `2 * |r| * |im z| = ‖z - r‖ * ‖z + r‖`.
-/
private lemma norm_sub_mul_norm_add_eq {r : ℝ} {z : ℂ} (hz : z ∈ sphere 0 |r|) :
    ‖z - r‖ * ‖z + r‖ = 2 * |r| * |z.im| := by
  have hz' : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [← sq_abs r, ← hz, ← normSq_eq_norm_sq, normSq_apply]
    ring
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  simp only [mul_pow, ← normSq_eq_norm_sq, normSq_apply, sq_abs]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, add_re, add_im, add_zero]
  linear_combination (z.re ^ 2 + z.im ^ 2 - r ^ 2) * hz'

/-- On the circle of radius `|r|` centered at the origin, `log |im z|` can be expressed through
the logarithmic distances to the two points `±r` of the circle. -/
private lemma log_abs_im_eq {r : ℝ} {z : ℂ} (hr : r ≠ 0) (hz : z ∈ sphere 0 |r|) :
    log |z.im| = log ‖z - r‖ + log ‖z - (-r : ℝ)‖ - (log |r| + log 2) := by
  have h := norm_sub_mul_norm_add_eq hz
  have h₂ : log (2 * |r|) = log |r| + log 2 := by
    rw [log_mul two_ne_zero (abs_ne_zero.2 hr), add_comm]
  rcases eq_or_ne z.im 0 with h₀ | h₀
  · -- The two points `z = ±r`, where both sides vanish
    rw [h₀, abs_zero, mul_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg] at h
    rcases h with rfl | rfl
    · have : ‖(r : ℂ) + r‖ = 2 * |r| := by
        rw [← two_mul, norm_mul, Complex.norm_two, norm_real, norm_eq_abs]
      rw [h₀, ofReal_neg, sub_neg_eq_add, this, h₂, sub_self]
      simp
    · have : ‖-(r : ℂ) - r‖ = 2 * |r| := by
        rw [← norm_neg, neg_sub, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_two, norm_real,
          norm_eq_abs]
      rw [h₀, ofReal_neg, sub_neg_eq_add, neg_add_cancel, this, h₂]
      simp
  · have h₁ : ‖z - r‖ * ‖z + r‖ ≠ 0 := by
      rw [h]
      positivity
    rw [ofReal_neg, sub_neg_eq_add, ← log_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁),
      h, log_mul (by positivity) (abs_ne_zero.2 h₀), h₂]
    ring

/-- The function `log |im z|` is circle integrable over every circle centered at the origin. -/
theorem circleIntegrable_log_abs_im (r : ℝ) : CircleIntegrable (fun z : ℂ ↦ log |z.im|) 0 r := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact circleIntegrable_zero_radius
  rw [circleIntegrable_congr (f₂ := fun z ↦ log ‖(z - r) * (z + r) / (2 * r)‖) fun z hz ↦ ?_]
  · exact MeromorphicOn.circleIntegrable_log_norm (by fun_prop)
  · simp only [norm_div, norm_mul, norm_sub_mul_norm_add_eq hz, Complex.norm_two, norm_real,
      norm_eq_abs]
    rw [mul_div_cancel_left₀ _ (by positivity)]

/-- For `r ≠ 0`, the circle average of `log |im z|` over the circle of radius `r` centered at the
origin equals `log |r| - log 2`. -/
theorem circleAverage_log_abs_im {r : ℝ} (hr : r ≠ 0) :
    circleAverage (fun z : ℂ ↦ log |z.im|) 0 r = log |r| - log 2 := by
  have hc (a : ℂ) : CircleIntegrable (log ‖· - a‖) 0 r := by fun_prop
  have hm (a : ℝ) (ha : |a| = |r|) : (a : ℂ) ∈ closedBall 0 |r| := by simp [ha]
  calc circleAverage (fun z : ℂ ↦ log |z.im|) 0 r
    _ = circleAverage ((log ‖· - (r : ℂ)‖) + (log ‖· - ((-r : ℝ) : ℂ)‖)
          - fun _ ↦ log |r| + log 2) 0 r :=
      circleAverage_congr_sphere fun z hz ↦ log_abs_im_eq hr hz
    _ = log |r| - log 2 := by
      rw [circleAverage_sub ((hc _).add (hc _)) (circleIntegrable_const _ _ _),
        circleAverage_add (hc _) (hc _), circleAverage_const,
        circleAverage_log_norm_sub_const_of_mem_closedBall (hm r rfl),
        circleAverage_log_norm_sub_const_of_mem_closedBall (hm (-r) (abs_neg r)), log_abs]
      ring

end Real

namespace ValueDistribution

/-- The characteristic function of the complex exponential is `T(r, exp) = |r| / π`. -/
theorem characteristic_exp_top {r : ℝ} : characteristic Complex.exp ⊤ r = |r| / π := by
  have hN : logCounting Complex.exp ⊤ = 0 := by
    rw [logCounting_top,
      negPart_eq_zero.2 (MeromorphicOn.AnalyticOnNhd.divisor_nonneg analyticOnNhd_cexp), map_zero]
  rw [characteristic, Pi.add_apply, hN, Pi.zero_apply, add_zero, proximity_top,
    ← Real.circleAverage_max_re_zero]
  congr with z
  rw [Complex.norm_exp, Real.posLog_apply, Real.log_exp, max_comm]

end ValueDistribution
