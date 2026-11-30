/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Bounds for the Gamma Function

This file establishes elementary bounds for the Gamma function. They are far from Stirling's
formula, but they determine `log ‖Γ s‖` up to an error of order `‖s‖` in the right half-plane,
and the growth of the entire function `1 / Γ` up to the same error in the whole plane. No
integral representation of `log Γ` is used.

## Main results

- `Complex.norm_Gamma_le_Gamma_re`: `‖Γ s‖ ≤ Γ (re s)` for `0 < re s`.
- `Real.rpow_sub_one_mul_exp_neg_le_Gamma` and `Real.Gamma_le_rpow_sub_one`:
  `x ^ (x - 1) * exp (-x) ≤ Γ x ≤ x ^ (x - 1)`, the upper bound for `1 ≤ x`; in logarithmic
  form `Real.mul_log_sub_le_log_Gamma` and `Real.log_Gamma_le_mul_log`.
- `Complex.norm_Gamma_div_Gamma_re_le`: the quotient `‖Γ (x + t * I)‖ / Γ x` is monotone in
  `x > 0`.
- `Complex.norm_Gamma_one_half_add_mul_I_sq`: `‖Γ (1 / 2 + t * I)‖ ^ 2 = π / cosh (π * t)`.
- `Complex.Gamma_re_le_norm_Gamma_mul_sqrt_cosh`: `Γ (re s) ≤ ‖Γ s‖ * √(cosh (π * im s))` for
  `1 / 2 ≤ re s`.
- `Complex.log_norm_Gamma_le` and `Complex.le_log_norm_Gamma`: the crude Stirling bound
  `re s * log ‖s‖ - 4 * ‖s‖ ≤ log ‖Γ s‖ ≤ re s * log ‖s‖` for `1 ≤ re s`.
- `Complex.posLog_norm_inv_Gamma_le`: the growth of the entire function `1 / Γ`,
  `log⁺ ‖(Γ s)⁻¹‖ ≤ max (-re s) 0 * log ‖s‖ + 5 * ‖s‖ + 4` for `1 ≤ ‖s‖`.

The file also contains the elementary bounds `Real.cosh_le_exp_abs` and
`Complex.norm_sin_le_exp_abs_im`.

The constants are not optimized. By Stirling's formula, the true asymptotic behavior is
`log ‖Γ s‖ = (re s - 1 / 2) * log ‖s‖ - im s * arg s - re s + O(1)`, uniformly in every sector
`|arg s| ≤ π - ε`.
-/

@[expose] public section

/- Project context: Gamma/Zeta work package A, see `VD/GammaZeta/PLAN-GammaZeta.md`, §3. -/

open Filter MeasureTheory Set Topology
open scoped Nat Real

/-!
## The Real Gamma Function
-/

namespace Real

/-- For `1 ≤ x`, the logarithm of `Γ x` is at most `(x - 1) * log x`. -/
theorem log_Gamma_le_mul_log {x : ℝ} (hx : 1 ≤ x) : log (Gamma x) ≤ (x - 1) * log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := convexOn_log_Gamma.slope_mono_adjacent (x := 1) (y := x) (z := x + 1)
    (by simp) (by simp; linarith) hx (by linarith)
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Gamma_one, log_one, sub_zero,
    Gamma_add_one (by positivity), log_mul (by positivity) (Gamma_pos_of_pos (by positivity)).ne',
    add_sub_cancel_left, div_one, add_sub_cancel_right, div_le_iff₀ (by linarith)] at h
  linarith

/-- For `1 ≤ x`, the Gamma function is bounded by `x ^ (x - 1)`. -/
theorem Gamma_le_rpow_sub_one {x : ℝ} (hx : 1 ≤ x) : Gamma x ≤ x ^ (x - 1) := by
  rw [← exp_log (Gamma_pos_of_pos (by linarith)), rpow_def_of_pos (by linarith), mul_comm]
  exact exp_le_exp.2 (log_Gamma_le_mul_log hx)

/-- For `0 < x`, the Gamma function is bounded below by `x ^ (x - 1) * exp (-x)`. -/
theorem rpow_sub_one_mul_exp_neg_le_Gamma {x : ℝ} (hx : 0 < x) :
    x ^ (x - 1) * exp (-x) ≤ Gamma x := by
  have hΓ : Gamma (x + 1) = ∫ t in Ioi 0, exp (-t) * t ^ x := by
    simp [Gamma_eq_integral (by positivity : 0 < x + 1)]
  have h : x ^ x * exp (-x) ≤ Gamma (x + 1) := by
    have hint : IntegrableOn (fun t ↦ exp (-t) * t ^ x) (Ioi 0) := by
      simpa using GammaIntegral_convergent (by positivity : 0 < x + 1)
    calc x ^ x * exp (-x)
      _ = ∫ t in Ioi x, x ^ x * exp (-t) := by rw [integral_const_mul, integral_exp_neg_Ioi]
      _ ≤ ∫ t in Ioi x, exp (-t) * t ^ x := by
        refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).const_mul _)
          (hint.mono_set (Ioi_subset_Ioi hx.le)) measurableSet_Ioi fun t ht ↦ ?_
        rw [mul_comm]
        gcongr
        exact ht.le
      _ ≤ ∫ t in Ioi 0, exp (-t) * t ^ x :=
        setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          have : 0 < t := ht
          positivity) (ae_of_all _ (Ioi_subset_Ioi hx.le))
      _ = Gamma (x + 1) := hΓ.symm
  rw [Gamma_add_one hx.ne', rpow_sub_one hx.ne'] at *
  rw [div_mul_eq_mul_div, div_le_iff₀ hx]
  linarith

/-- For `0 < x`, the logarithm of `Γ x` is at least `(x - 1) * log x - x`. -/
theorem mul_log_sub_le_log_Gamma {x : ℝ} (hx : 0 < x) : (x - 1) * log x - x ≤ log (Gamma x) := by
  have := log_le_log (by positivity) (rpow_sub_one_mul_exp_neg_le_Gamma hx)
  rwa [log_mul (by positivity) (by positivity), log_rpow hx, log_exp, ← sub_eq_add_neg] at this

end Real

/-!
## Auxiliary Estimates for Trigonometric Functions
-/

/-- The hyperbolic cosine is bounded by the exponential of the absolute value. -/
theorem Real.cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h₁ := Real.exp_le_exp.2 (le_abs_self x)
  have h₂ := Real.exp_le_exp.2 (neg_le_abs x)
  linarith

/-- The complex sine is bounded by the exponential of the absolute value of the imaginary
part. -/
theorem Complex.norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h : Complex.sin z = (Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2 := by
    rw [← two_sin]
    ring
  rw [h, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp, neg_mul, neg_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub,
    neg_neg]
  have h₁ := Real.exp_le_exp.2 (le_abs_self z.im)
  have h₂ := Real.exp_le_exp.2 (neg_le_abs z.im)
  linarith

/-- The complex cosine is bounded by the exponential of the absolute value of the imaginary
part. -/
theorem Complex.norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  simpa [Complex.sin_add_pi_div_two] using Complex.norm_sin_le_exp_abs_im (z + π / 2)

/-- The complex sine is bounded below by the hyperbolic sine of the imaginary part. -/
theorem Complex.abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have h : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
    rw [Complex.sin_eq, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh, ← ofReal_mul,
      ← ofReal_mul, ← normSq_eq_norm_sq, normSq_add_mul_I]
    linear_combination Real.sin z.re ^ 2 * Real.cosh_sq z.im +
      Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq_abs, h]
  nlinarith [sq_nonneg (Real.sin z.re)]

/-!
## The Complex Gamma Function
-/

namespace Complex

/-- For `0 < re s`, the norm of `Γ s` is bounded by `Γ (re s)`. -/
theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
  simp [norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]

/-- Comparison of the Euler sequences of `Γ (x + t * I)` and `Γ (y + t * I)`, auxiliary to
`Complex.norm_Gamma_div_Gamma_re_le`. -/
private lemma norm_GammaSeq_mul_GammaSeq_le {x y : ℝ} (t : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq (x + t * I) n‖ * Real.GammaSeq y n
      ≤ ‖GammaSeq (y + t * I) n‖ * Real.GammaSeq x n := by
  have hy : 0 < y := hx.trans_le hxy
  have key (u : ℝ) : ∏ j ∈ Finset.range (n + 1), ‖(u : ℂ) + t * I + j‖
      = ∏ j ∈ Finset.range (n + 1), √((u + j) ^ 2 + t ^ 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← norm_add_mul_I]
    push_cast
    ring_nf
  simp only [GammaSeq, Real.GammaSeq, norm_div, norm_mul, norm_prod, norm_natCast_cpow_of_pos hn,
    add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    Complex.norm_natCast, key]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm ((n : ℝ) ^ y * _)]
  refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
  · refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (Finset.prod_pos fun j _ ↦ by positivity)
    exact Real.sqrt_pos.2 (by positivity)
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    have hX : 0 ≤ x + j := by positivity
    have hY : 0 ≤ y + j := by positivity
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have : (x + j) ^ 2 ≤ (y + j) ^ 2 := by gcongr
    nlinarith [sq_nonneg t]

/-- For fixed imaginary part, the quotient `‖Γ (x + t * I)‖ / Γ x` is monotone in the real part
`x > 0`. -/
theorem norm_Gamma_div_Gamma_re_le {x y : ℝ} (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ‖Gamma (x + t * I)‖ / Real.Gamma x ≤ ‖Gamma (y + t * I)‖ / Real.Gamma y := by
  rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos (hx.trans_le hxy))]
  exact le_of_tendsto_of_tendsto
    ((GammaSeq_tendsto_Gamma _).norm.mul (Real.GammaSeq_tendsto_Gamma y))
    ((GammaSeq_tendsto_Gamma _).norm.mul (Real.GammaSeq_tendsto_Gamma x))
    ((eventually_gt_atTop 0).mono fun n hn ↦ norm_GammaSeq_mul_GammaSeq_le t hx hxy hn)

/-- On the critical line, the norm of the Gamma function is given by
`‖Γ (1 / 2 + t * I)‖ ^ 2 = π / cosh (π * t)`. -/
theorem norm_Gamma_one_half_add_mul_I_sq (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ ^ 2 = π / Real.cosh (π * t) := by
  have h := Gamma_mul_Gamma_one_sub (1 / 2 + t * I)
  have h₁ : 1 - (1 / 2 + t * I) = (starRingEnd ℂ) (1 / 2 + t * I) := by
    apply Complex.ext <;> norm_num
  have h₂ : sin (π * (1 / 2 + t * I)) = Real.cosh (π * t) := by
    rw [show (π : ℂ) * (1 / 2 + t * I) = (π * t : ℝ) * I + π / 2 by
      push_cast; ring, sin_add_pi_div_two, cos_mul_I, ofReal_cosh]
  rw [h₁, Gamma_conj, RCLike.mul_conj, h₂] at h
  apply ofReal_injective
  push_cast at h ⊢
  exact h

/-- For `1 / 2 ≤ re s`, the Gamma function is bounded below by
`Γ (re s) / √(cosh (π * im s))`. -/
theorem Gamma_re_le_norm_Gamma_mul_sqrt_cosh {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Real.Gamma s.re ≤ ‖Gamma s‖ * √(Real.cosh (π * s.im)) := by
  have h := norm_Gamma_div_Gamma_re_le s.im (by norm_num : (0 : ℝ) < 1 / 2) hs
  have h₁ : ‖Gamma (((1 / 2 : ℝ) : ℂ) + s.im * I)‖
      = √π / √(Real.cosh (π * s.im)) := by
    rw [← Real.sqrt_div' _ (Real.cosh_pos _).le, ← norm_Gamma_one_half_add_mul_I_sq,
      Real.sqrt_sq (norm_nonneg _)]
    push_cast
    rfl
  have hc := Real.sqrt_pos.2 (Real.cosh_pos (π * s.im))
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  rw [h₁, Real.Gamma_one_half_eq, re_add_im, div_div, div_le_div_iff₀ (by positivity)
    (Real.Gamma_pos_of_pos (by linarith))] at h
  nlinarith

/-!
## The Crude Stirling Bound
-/

/-- **Crude Stirling bound**, upper half: for `1 ≤ re s`, the logarithm of `‖Γ s‖` is at most
`re s * log ‖s‖`. -/
theorem log_norm_Gamma_le {s : ℂ} (hs : 1 ≤ s.re) : Real.log ‖Gamma s‖ ≤ s.re * Real.log ‖s‖ := by
  have hσ : 0 < s.re := by linarith
  have h₁ := Real.log_le_log (by linarith) (re_le_norm s)
  have h₂ := Real.log_nonneg hs
  calc Real.log ‖Gamma s‖
    _ ≤ Real.log (Real.Gamma s.re) :=
      Real.log_le_log (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hσ)) (norm_Gamma_le_Gamma_re hσ)
    _ ≤ (s.re - 1) * Real.log s.re := Real.log_Gamma_le_mul_log hs
    _ ≤ s.re * Real.log ‖s‖ := by nlinarith

/-- **Crude Stirling bound**, lower half: for `1 ≤ re s`, the logarithm of `‖Γ s‖` is at least
`re s * log ‖s‖ - 4 * ‖s‖`. -/
theorem le_log_norm_Gamma {s : ℂ} (hs : 1 ≤ s.re) :
    s.re * Real.log ‖s‖ - 4 * ‖s‖ ≤ Real.log ‖Gamma s‖ := by
  have hσ : 0 < s.re := by linarith
  have hr : s.re ≤ ‖s‖ := re_le_norm s
  have ht : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have hΓ : 0 < ‖Gamma s‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos hσ)
  -- Lower bound in terms of the real Gamma function and the hyperbolic cosine
  have h₁ : Real.log (Real.Gamma s.re) ≤ Real.log ‖Gamma s‖ + π * |s.im| / 2 := by
    have hc : √(Real.cosh (π * s.im)) ≤ Real.exp (π * |s.im| / 2) := by
      rw [Real.sqrt_le_iff, ← Real.exp_natCast_mul]
      refine ⟨(Real.exp_pos _).le, (Real.cosh_le_exp_abs _).trans_eq ?_⟩
      rw [abs_mul, abs_of_pos Real.pi_pos]
      push_cast
      ring_nf
    calc Real.log (Real.Gamma s.re)
      _ ≤ Real.log (‖Gamma s‖ * Real.exp (π * |s.im| / 2)) :=
        Real.log_le_log (Real.Gamma_pos_of_pos hσ)
          ((Gamma_re_le_norm_Gamma_mul_sqrt_cosh (by linarith)).trans (by gcongr))
      _ = Real.log ‖Gamma s‖ + π * |s.im| / 2 := by
        rw [Real.log_mul hΓ.ne' (Real.exp_pos _).ne', Real.log_exp]
  -- `re s * log (‖s‖ / re s) ≤ ‖s‖ - re s`
  have h₂ : s.re * Real.log ‖s‖ - s.re * Real.log s.re ≤ ‖s‖ - s.re := by
    have := Real.log_le_sub_one_of_pos (div_pos (hσ.trans_le hr) hσ)
    rw [Real.log_div (by linarith) hσ.ne'] at this
    have := mul_le_mul_of_nonneg_left this hσ.le
    rwa [mul_sub, mul_sub, mul_div_cancel₀ _ hσ.ne', mul_one] at this
  have h₃ := Real.log_le_sub_one_of_pos hσ
  have h₄ := Real.mul_log_sub_le_log_Gamma hσ
  have h₅ : π * |s.im| ≤ 4 * ‖s‖ := mul_le_mul Real.pi_le_four ht (abs_nonneg _) (by norm_num)
  linarith

/-- For `re s ≤ 0` and `1 ≤ ‖s‖`, the quantity `(1 - re s) * log ‖1 - s‖`, which appears in the
crude Stirling bound for `Γ (1 - s)`, is at most `-re s * log ‖s‖ + ‖s‖ + 1`. -/
theorem one_sub_re_mul_log_norm_one_sub_le {s : ℂ} (hs : s.re ≤ 0) (hs' : 1 ≤ ‖s‖) :
    (1 - s.re) * Real.log ‖1 - s‖ ≤ -s.re * Real.log ‖s‖ + ‖s‖ + 1 := by
  have hr₀ : 0 < ‖s‖ := by linarith
  have h1s : ‖1 - s‖ ≤ 1 + ‖s‖ := by simpa using norm_sub_le (1 : ℂ) s
  have hL₁ := Real.log_le_log (by linarith [re_le_norm (1 - s), show (1 - s).re = 1 - s.re by simp])
    h1s
  have hL₂ : Real.log (1 + ‖s‖) ≤ ‖s‖ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ‖s‖)]
  have hL₃ : Real.log (1 + ‖s‖) - Real.log ‖s‖ ≤ 1 / ‖s‖ := by
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + ‖s‖) hr₀)
    rwa [Real.log_div (by linarith) hr₀.ne', add_div, div_self hr₀.ne', add_sub_cancel_right]
      at this
  have e₁ := mul_le_mul_of_nonneg_left hL₁ (by linarith : 0 ≤ 1 - s.re)
  have e₂ := mul_le_mul_of_nonneg_left hL₃ (by linarith : 0 ≤ -s.re)
  have e₃ : -s.re * (1 / ‖s‖) ≤ 1 := by
    rw [mul_one_div, div_le_one hr₀]
    exact (neg_le_abs _).trans (abs_re_le_norm s)
  linarith

/-!
## Growth of the Reciprocal Gamma Function
-/

/-- The growth of the entire function `1 / Γ`: for `1 ≤ ‖s‖`, the positive part of the logarithm
of `‖(Γ s)⁻¹‖` is at most `max (-re s) 0 * log ‖s‖ + 5 * ‖s‖ + 4`. -/
theorem posLog_norm_inv_Gamma_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    log⁺ ‖(Gamma s)⁻¹‖ ≤ max (-s.re) 0 * Real.log ‖s‖ + 5 * ‖s‖ + 4 := by
  have hlog : 0 ≤ Real.log ‖s‖ := Real.log_nonneg hs
  have hr : Real.log ‖s‖ ≤ ‖s‖ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hs₀ : s ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [Real.posLog_apply]
  refine max_le (by positivity) ?_
  rcases eq_or_ne (Gamma s) 0 with h | h
  · simp only [h, inv_zero, norm_zero, Real.log_zero]
    positivity
  rcases le_or_gt 0 s.re with hσ | hσ
  · -- Right half-plane: use `Γ (s + 1) = s * Γ s`
    have hσ₁ : 1 ≤ (s + 1).re := by simpa using hσ
    have hΓ₁ : Gamma (s + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
    have h₁ : (Gamma s)⁻¹ = s / Gamma (s + 1) := by
      rw [Gamma_add_one s hs₀]
      field_simp
    have h₂ := le_log_norm_Gamma hσ₁
    have h₃ : 0 ≤ Real.log ‖s + 1‖ := Real.log_nonneg (hσ₁.trans (re_le_norm _))
    have h₄ : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
    rw [h₁, norm_div, Real.log_div (norm_ne_zero_iff.2 hs₀) (norm_ne_zero_iff.2 hΓ₁)]
    have : 0 ≤ max (-s.re) 0 * Real.log ‖s‖ := by positivity
    have : 0 ≤ (s + 1).re * Real.log ‖s + 1‖ := mul_nonneg (by linarith) h₃
    linarith
  · -- Left half-plane: use the reflection formula
    have hσ₁ : 1 ≤ (1 - s).re := by simp; linarith
    have hΓ₁ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
    have hrefl := Gamma_mul_Gamma_one_sub s
    have hsin : sin (π * s) ≠ 0 := by
      intro h₀
      rw [h₀, div_zero] at hrefl
      exact mul_ne_zero h hΓ₁ hrefl
    have h₁ : (Gamma s)⁻¹ = Gamma (1 - s) * sin (π * s) / π := by
      rw [eq_div_iff hsin] at hrefl
      rw [mul_comm (π : ℂ) s] at hrefl
      field_simp
      linear_combination -hrefl
    have hΓ₂ : 0 < ‖Gamma (1 - s)‖ := norm_pos_iff.2 hΓ₁
    have hsin₂ : 0 < ‖sin (π * s)‖ := norm_pos_iff.2 hsin
    rw [h₁, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.log_div (mul_pos hΓ₂ hsin₂).ne' Real.pi_pos.ne', Real.log_mul hΓ₂.ne' hsin₂.ne',
      max_eq_left (by linarith)]
    -- The three factors of the reflection formula
    have hA := log_norm_Gamma_le hσ₁
    have hB : Real.log ‖sin (π * s)‖ ≤ π * |s.im| := by
      rw [Real.log_le_iff_le_exp hsin₂]
      refine (norm_sin_le_exp_abs_im _).trans_eq ?_
      simp [abs_mul, abs_of_pos Real.pi_pos]
    have hC : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.one_le_pi_div_two])
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre] at hA
    have e₁ := one_sub_re_mul_log_norm_one_sub_le hσ.le hs
    have e₄ : π * |s.im| ≤ 4 * ‖s‖ :=
      mul_le_mul Real.pi_le_four (abs_im_le_norm s) (abs_nonneg _) (by norm_num)
    linarith

end Complex
