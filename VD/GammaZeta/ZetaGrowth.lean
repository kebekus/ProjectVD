/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.ZetaValues
public import VD.GammaZeta.GammaBounds

/-!
# Growth of the Riemann Zeta Function

This file establishes elementary growth bounds for the Riemann zeta function in the whole complex
plane, without any input from the theory of its zeros: the Dirichlet series in a right
half-plane, the functional equation together with bounds for the Gamma function in the left
half-plane, and boundedness of the completed zeta function in vertical strips in between.

## Main results

- `norm_mellin_le`, `WeakFEPair.exists_norm_Λ₀_le`, `exists_norm_completedRiemannZeta₀_le`:
  Mellin transforms, and hence the entire functions `Λ₀` attached to functional equation pairs,
  are bounded in closed vertical strips of convergence.
- `norm_riemannZeta_sub_one_le`, `le_norm_riemannZeta_sub_one`:
  `2 ^ (-re s) / 2 ≤ ‖ζ s - 1‖ ≤ 3 * 2 ^ (-re s)`, the upper bound for `2 ≤ re s`, the lower
  bound for `6 ≤ re s`.
- `exists_posLog_norm_riemannZeta_le`: the growth bound
  `log⁺ ‖ζ s‖ ≤ max (-re s) 0 * log ‖s‖ + A * ‖s‖` for `3 ≤ ‖s‖`.
- `rpow_mul_Gamma_mul_min_le_norm_riemannZeta`: the lower bound
  `(2 * π) ^ re s * Γ (1 - re s) * min 1 |im s| ≤ 48 * ‖ζ s‖` for `re s ≤ -1`.
- `tendsto_rpow_neg_mul_Gamma_one_add`: `(2 * π) ^ (-x) * Γ (1 + x)` tends to infinity.
-/

@[expose] public section

/- Project context: Gamma/Zeta work package D, see `VD/GammaZeta/PLAN-GammaZeta.md`, §6. -/

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-!
## Mellin Transforms in Vertical Strips
-/

/-- The Mellin transform is bounded on a closed vertical strip whose boundary lines lie in the
region of convergence. -/
theorem norm_mellin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    {a b : ℝ} (ha : MellinConvergent f a) (hb : MellinConvergent f b) {s : ℂ}
    (has : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖mellin f s‖ ≤ (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((a : ℂ) - 1) • f t‖)
      + ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((b : ℂ) - 1) • f t‖ := by
  rw [← integral_add ha.norm hb.norm]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (ha.norm.add hb.norm) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re, one_re]
  rw [← add_mul]
  gcongr
  rcases le_or_gt 1 t with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re - 1 ≤ b - 1),
      Real.rpow_nonneg ht.le (a - 1)]
  · linarith [Real.rpow_le_rpow_of_exponent_ge ht h.le (by linarith : a - 1 ≤ s.re - 1),
      Real.rpow_nonneg ht.le (b - 1)]

/-- The entire function `Λ₀` attached to a functional equation pair is bounded on closed vertical
strips. -/
theorem WeakFEPair.exists_norm_Λ₀_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : WeakFEPair E) (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C := by
  have h (x : ℝ) : MellinConvergent P.f_modif x := (P.isStrongFEPair_toStrongFEPair.hasMellin x).1
  exact ⟨_, fun s has hsb ↦ norm_mellin_le (h a) (h b) has hsb⟩

/-- The entire function `completedRiemannZeta₀` is bounded on closed vertical strips. -/
theorem exists_norm_completedRiemannZeta₀_le (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (HurwitzZeta.hurwitzEvenFEPair 0).exists_norm_Λ₀_le (a / 2) (b / 2)
  refine ⟨C / 2, fun s has hsb ↦ ?_⟩
  have : completedRiemannZeta₀ s = (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2) / 2 := rfl
  rw [this, norm_div, Complex.norm_two]
  gcongr
  exact hC _ (by simp; linarith) (by simp; linarith)

/-!
## The Zeta Function in a Right Half-Plane
-/

/-- Auxiliary estimate for the terms of the Dirichlet series. -/
private lemma one_div_rpow_le {m σ : ℝ} (hm : 3 ≤ m) (hσ : 2 ≤ σ) :
    1 / m ^ σ ≤ 9 * 3 ^ (-σ) * (1 / m ^ 2) := by
  have h := Real.rpow_le_rpow (by norm_num) hm (by linarith : 0 ≤ σ - 2)
  rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by linarith), Real.rpow_two, Real.rpow_two,
    div_le_div_iff₀ (by norm_num) (by positivity)] at h
  rw [Real.rpow_neg (by norm_num), show 9 * ((3 : ℝ) ^ σ)⁻¹ * (1 / m ^ 2) = 9 / (3 ^ σ * m ^ 2) by
    field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For `σ ≤ τ`, `(3 / 2) ^ σ * 2 ^ τ ≤ 3 ^ τ`. -/
private lemma rpow_mul_two_rpow_le {σ τ : ℝ} (h : σ ≤ τ) :
    ((3 : ℝ) / 2) ^ σ * (2 : ℝ) ^ τ ≤ (3 : ℝ) ^ τ := by
  rw [show (3 : ℝ) = 3 / 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    show (3 / 2 * 2 : ℝ) / 2 = 3 / 2 by norm_num]
  gcongr
  norm_num

/-- Peeling off the first two terms of the Dirichlet series: for `2 ≤ re s`,
`‖ζ s - 1 - 2 ^ (-s)‖ ≤ 4 * 3 ^ (-re s)`. -/
private lemma norm_riemannZeta_sub_one_sub_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1 - 2 ^ (-s)‖ ≤ 4 * 3 ^ (-s.re) := by
  have hσ : 1 < s.re := by linarith
  set f : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    simpa [hf] using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hσ)
  have h₁ : riemannZeta s - 1 - 2 ^ (-s) = ∑' n : ℕ, f (n + 1 + 1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hσ, hsum.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).2 hsum).tsum_eq_zero_add]
    simp only [hf, Nat.cast_zero, zero_add, one_cpow, Nat.cast_one, cpow_neg, one_div]
    ring_nf
  have hg : HasSum (fun n : ℕ ↦ 9 * 3 ^ (-s.re) * (1 / ((n + 3 : ℕ) : ℝ) ^ 2))
      (9 * 3 ^ (-s.re) * (π ^ 2 / 6 - 5 / 4)) := by
    have := ((hasSum_nat_add_iff' 3).2 hasSum_zeta_two).mul_left (9 * 3 ^ (-s.re))
    convert this using 2
    simp [Finset.sum_range_succ]
    norm_num
  rw [h₁]
  refine (tsum_of_norm_bounded hg fun n ↦ ?_).trans ?_
  · have hm : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have : f (n + 1 + 1) = 1 / (((n + 3 : ℕ) : ℝ) : ℂ) ^ s := by
      simp only [hf]
      push_cast
      ring_nf
    rw [this, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact one_div_rpow_le hm hs
  · have h₃ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-s.re)
    have hπ : π ^ 2 / 6 - 5 / 4 ≤ 4 / 9 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hπ h₃.le]

/-- The norm of `2 ^ (-s)`. -/
private lemma norm_two_cpow_neg (s : ℂ) : ‖(2 : ℂ) ^ (-s)‖ = 2 ^ (-s.re) := by
  simpa using norm_cpow_eq_rpow_re_of_pos two_pos (-s)

/-- For `2 ≤ re s`, `‖ζ s - 1‖ ≤ 3 * 2 ^ (-re s)`. -/
theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 * 2 ^ (-s.re) := by
  have h₁ := norm_riemannZeta_sub_one_sub_le hs
  have h₂ := norm_add_le (2 ^ (-s)) (riemannZeta s - 1 - 2 ^ (-s))
  rw [add_sub_cancel, norm_two_cpow_neg] at h₂
  have h₃ : (4 : ℝ) * (3 : ℝ) ^ (-s.re) ≤ 2 * (2 : ℝ) ^ (-s.re) := by
    have := rpow_mul_two_rpow_le hs
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at this
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s.re]
  linarith

/-- For `6 ≤ re s`, `2 ^ (-re s) / 2 ≤ ‖ζ s - 1‖`. -/
theorem le_norm_riemannZeta_sub_one {s : ℂ} (hs : 6 ≤ s.re) :
    2 ^ (-s.re) / 2 ≤ ‖riemannZeta s - 1‖ := by
  have h₁ := norm_riemannZeta_sub_one_sub_le (by linarith : 2 ≤ s.re)
  have h₂ := norm_sub_le (riemannZeta s - 1) (riemannZeta s - 1 - 2 ^ (-s))
  rw [sub_sub_cancel, norm_two_cpow_neg] at h₂
  have h₃ : (4 : ℝ) * (3 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) / 2 := by
    have := rpow_mul_two_rpow_le hs
    rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast] at this
    norm_num at this
    have h2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s.re
    have h3 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) s.re
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      show (4 : ℝ) * ((3 : ℝ) ^ s.re)⁻¹ = 4 / 3 ^ s.re by ring,
      show ((2 : ℝ) ^ s.re)⁻¹ / 2 = 1 / (2 * 2 ^ s.re) by field_simp,
      div_le_div_iff₀ h3 (by positivity)]
    linarith
  linarith

/-- For `2 ≤ re s`, `1 / 4 ≤ ‖ζ s‖ ≤ 7 / 4`. -/
theorem norm_riemannZeta_mem_Icc {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 4 ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ 7 / 4 := by
  have h₁ := norm_riemannZeta_sub_one_le hs
  have h₂ : (2 : ℝ) ^ (-s.re) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-s.re)
      _ ≤ 2 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num [Real.rpow_neg, Real.rpow_two]
  have h₃ := norm_sub_le (riemannZeta s) (riemannZeta s - 1)
  have h₄ := norm_add_le (riemannZeta s - 1) 1
  rw [sub_sub_cancel, norm_one] at h₃
  rw [sub_add_cancel, norm_one] at h₄
  constructor <;> linarith

/-!
## Growth of the Zeta Function
-/

/-- Growth bound for the Riemann zeta function in the whole plane: there is a constant `A` such
that `log⁺ ‖ζ s‖ ≤ max (-re s) 0 * log ‖s‖ + A * ‖s‖` for all `s` with `3 ≤ ‖s‖`. -/
theorem exists_posLog_norm_riemannZeta_le :
    ∃ A, ∀ s : ℂ, 3 ≤ ‖s‖ →
      log⁺ ‖riemannZeta s‖ ≤ max (-s.re) 0 * Real.log ‖s‖ + A * ‖s‖ := by
  obtain ⟨C, hC⟩ := exists_norm_completedRiemannZeta₀_le (-1) 2
  set K := log⁺ ((|C| + 1) * π) with hK_def
  refine ⟨K + 10, fun s hs ↦ ?_⟩
  have hK : 0 ≤ K := Real.posLog_nonneg
  have hlog : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
  have hlog' : Real.log ‖s‖ ≤ ‖s‖ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ‖s‖)]
  have hmax : 0 ≤ max (-s.re) 0 * Real.log ‖s‖ := by positivity
  have hKs : K ≤ K * ‖s‖ := le_mul_of_one_le_right hK (by linarith)
  have hs₀ : s ≠ 0 := norm_pos_iff.1 (by linarith)
  have hlog2 := Real.log_two_lt_d9
  have hn (x : ℂ) : -1 ≤ ‖x‖ := by linarith [norm_nonneg x]
  rcases le_or_gt 2 s.re with h₁ | h₁
  · -- Right half-plane: the Dirichlet series
    have : log⁺ ‖riemannZeta s‖ ≤ log⁺ 2 :=
      Real.posLog_le_posLog (hn _)
        (by linarith [(norm_riemannZeta_mem_Icc h₁).2])
    rw [Real.posLog_eq_log (x := 2) (by norm_num)] at this
    nlinarith
  rcases le_or_gt (-1) s.re with h₂ | h₂
  · -- Critical strip: `ζ = Λ / Γℝ`
    have hΛ : ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖ ≤ |C| + 1 := by
      have e₁ : ‖1 / s‖ ≤ 1 / 3 := by
        rw [norm_div, norm_one]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hs
      have e₂ : ‖1 / (1 - s)‖ ≤ 1 / 2 := by
        have : 2 ≤ ‖1 - s‖ := by
          rw [norm_sub_rev]
          linarith [norm_sub_norm_le s 1, norm_one (α := ℂ)]
        rw [norm_div, norm_one]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
      have e₃ := (hC s h₂ h₁.le).trans (le_abs_self C)
      calc ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖
        _ ≤ ‖completedRiemannZeta₀ s‖ + ‖1 / s‖ + ‖1 / (1 - s)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ |C| + 1 := by linarith
    have hπ : ‖((π : ℂ) ^ (-s / 2))⁻¹‖ ≤ π := by
      rw [norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
      calc π ^ (-(-s / 2).re)
        _ ≤ π ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by simp; linarith)
        _ = π := Real.rpow_one π
    have hs2 : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_two]
    have hΓ := posLog_norm_inv_Gamma_le (s := s / 2) (by rw [hs2]; linarith)
    have e₄ : max (-(s / 2).re) 0 * Real.log ‖s / 2‖ ≤ 1 / 2 * Real.log ‖s‖ :=
      mul_le_mul (max_le (by simp; linarith) (by norm_num))
        (Real.log_le_log (by rw [hs2]; linarith) (by rw [hs2]; linarith))
        (Real.log_nonneg (by rw [hs2]; linarith)) (by norm_num)
    rw [riemannZeta_eq_completedRiemannZeta₀ hs₀, div_eq_mul_inv, mul_inv]
    calc log⁺ ‖(completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) *
          (((π : ℂ) ^ (-s / 2))⁻¹ * (Gamma (s / 2))⁻¹)‖
      _ ≤ log⁺ (((|C| + 1) * π) * ‖(Gamma (s / 2))⁻¹‖) := by
        refine Real.posLog_le_posLog (hn _) ?_
        rw [norm_mul, norm_mul, ← mul_assoc]
        gcongr
      _ ≤ K + log⁺ ‖(Gamma (s / 2))⁻¹‖ := Real.posLog_mul
      _ ≤ max (-s.re) 0 * Real.log ‖s‖ + (K + 10) * ‖s‖ := by
        rw [hs2] at hΓ e₄
        linarith
  · -- Left half-plane: the functional equation
    have hre : (1 - s).re = 1 - s.re := by simp
    have hfe := riemannZeta_one_sub (s := 1 - s)
      (fun n h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    rw [sub_sub_cancel] at hfe
    have e₁ : ‖2 * (2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_two, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have : (2 * π) ^ (-(1 - s)).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith)
      linarith
    have e₂ : ‖cos (π * (1 - s) / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
      refine (norm_cos_le_exp_abs_im _).trans_eq ?_
      congr 1
      simp [abs_div, abs_mul, abs_of_pos Real.pi_pos]
    have e₃ : ‖riemannZeta (1 - s)‖ ≤ 2 := by
      linarith [(norm_riemannZeta_mem_Icc (by linarith : 2 ≤ (1 - s).re)).2]
    have e₄ : log⁺ ‖Gamma (1 - s)‖ ≤ (1 - s.re) * Real.log ‖1 - s‖ := by
      have := log_norm_Gamma_le (by linarith : 1 ≤ (1 - s).re)
      rw [hre] at this
      rw [Real.posLog_apply]
      exact max_le (mul_nonneg (by linarith)
        (Real.log_nonneg ((by linarith : 1 ≤ (1 - s).re).trans (re_le_norm _)))) this
    have e₅ := one_sub_re_mul_log_norm_one_sub_le (by linarith : s.re ≤ 0) (by linarith)
    have e₆ : π * |s.im| / 2 ≤ 2 * ‖s‖ := by
      nlinarith [Real.pi_le_four, abs_im_le_norm s, abs_nonneg s.im]
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    rw [hfe, max_eq_left (by linarith)]
    calc log⁺ ‖2 * (2 * (π : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) * cos (π * (1 - s) / 2) *
          riemannZeta (1 - s)‖
      _ ≤ log⁺ (4 * (‖Gamma (1 - s)‖ * Real.exp (π * |s.im| / 2))) := by
        refine Real.posLog_le_posLog (hn _) ?_
        rw [norm_mul, norm_mul, norm_mul]
        calc _ ≤ 2 * ‖Gamma (1 - s)‖ * Real.exp (π * |s.im| / 2) * 2 := by gcongr
          _ = _ := by ring
      _ ≤ log⁺ 4 + (log⁺ ‖Gamma (1 - s)‖ + log⁺ (Real.exp (π * |s.im| / 2))) :=
        Real.posLog_mul.trans (by gcongr; exact Real.posLog_mul)
      _ ≤ -s.re * Real.log ‖s‖ + (K + 10) * ‖s‖ := by
        rw [Real.posLog_eq_log (x := 4) (by norm_num), Real.posLog_apply (x := Real.exp _),
          Real.log_exp,
          max_eq_right (by positivity)]
        linarith

/-!
## A Lower Bound in the Left Half-Plane
-/

/-- Lower bound for the hyperbolic sine. -/
private lemma sqrt_cosh_mul_le_abs_sinh (y : ℝ) :
    √(Real.cosh (2 * y)) * (1 - Real.exp (-(2 * |y|))) / 2 ≤ |Real.sinh y| := by
  rw [Real.abs_sinh, ← Real.cosh_abs (2 * y), abs_mul, abs_two]
  set u := |y|
  have hu : 0 ≤ u := abs_nonneg y
  have h₁ : √(Real.cosh (2 * u)) ≤ Real.exp u := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, (Real.cosh_le_exp_abs _).trans_eq ?_⟩
    rw [abs_of_nonneg (by positivity), ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h₂ : 0 ≤ 1 - Real.exp (-(2 * u)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    linarith
  have h₃ : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
    rw [← Real.exp_add]
    ring_nf
  calc √(Real.cosh (2 * u)) * (1 - Real.exp (-(2 * u))) / 2
    _ ≤ Real.exp u * (1 - Real.exp (-(2 * u))) / 2 := by gcongr
    _ = Real.sinh u := by rw [Real.sinh_eq, mul_sub, mul_one, h₃]

/-- Lower bound for `1 - exp (-π * |t|)`. -/
private lemma three_div_four_mul_min_le (t : ℝ) :
    3 / 4 * min 1 |t| ≤ 1 - Real.exp (-(π * |t|)) := by
  set x := π * |t|
  have hx : 0 ≤ x := by positivity
  have he : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])
  have h : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
  refine le_trans ?_ (by linarith : 1 - 1 / (1 + x) ≤ 1 - Real.exp (-x))
  rw [h, le_div_iff₀ (by positivity)]
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_le_four
  rcases le_or_gt 1 |t| with h₁ | h₁
  · rw [min_eq_left h₁]
    nlinarith
  · rw [min_eq_right h₁.le]
    nlinarith [abs_nonneg t]

/-- Lower bound for the Riemann zeta function in the left half-plane, uniform in the imaginary
part away from the real axis: for `re s ≤ -1`,
`(2 * π) ^ re s * Γ (1 - re s) * min 1 |im s| ≤ 48 * ‖ζ s‖`. -/
theorem rpow_mul_Gamma_mul_min_le_norm_riemannZeta {s : ℂ} (hs : s.re ≤ -1) :
    (2 * π) ^ s.re * Real.Gamma (1 - s.re) * min 1 |s.im| ≤ 48 * ‖riemannZeta s‖ := by
  have hre : (1 - s).re = 1 - s.re := by simp
  have hfe := riemannZeta_one_sub (s := 1 - s)
    (fun n h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
  rw [sub_sub_cancel, show π * (1 - s) / 2 = π / 2 - π * s / 2 by ring, cos_pi_div_two_sub] at hfe
  set P := (2 * π) ^ s.re
  set G := Real.Gamma (1 - s.re)
  set c := √(Real.cosh (π * s.im))
  set e := Real.exp (-(π * |s.im|))
  have h2π : 0 < 2 * π := by positivity
  have hP : 0 < P := Real.rpow_pos_of_pos h2π _
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  have hc : 0 < c := Real.sqrt_pos.2 (Real.cosh_pos _)
  -- The four factors of the functional equation
  have h₁ : ‖2 * (2 * (π : ℂ)) ^ (-(1 - s))‖ = P / π := by
    rw [norm_mul, Complex.norm_two, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos h2π, show (-(1 - s)).re = s.re - 1 by simp,
      Real.rpow_sub_one h2π.ne']
    field_simp
    rfl
  have h₂ : G ≤ ‖Gamma (1 - s)‖ * c := by
    have := Gamma_re_le_norm_Gamma_mul_sqrt_cosh (s := 1 - s) (by linarith)
    simpa [hre, c, mul_neg, Real.cosh_neg] using this
  have h₃ : c * (1 - e) / 2 ≤ ‖sin (π * s / 2)‖ := by
    have := sqrt_cosh_mul_le_abs_sinh (π * s.im / 2)
    have him : (π * s / 2 : ℂ).im = π * s.im / 2 := by simp
    rw [show 2 * (π * s.im / 2) = π * s.im by ring, abs_div, abs_mul, abs_two,
      abs_of_pos Real.pi_pos, show 2 * (π * |s.im| / 2) = π * |s.im| by ring] at this
    exact this.trans (him ▸ abs_sinh_im_le_norm_sin _)
  have h₄ : 1 / 4 ≤ ‖riemannZeta (1 - s)‖ :=
    (norm_riemannZeta_mem_Icc (by linarith : 2 ≤ (1 - s).re)).1
  have h₅ := three_div_four_mul_min_le s.im
  -- Combination
  have he : 0 ≤ 1 - e :=
    (mul_nonneg (by norm_num) (le_min zero_le_one (abs_nonneg s.im))).trans h₅
  have k₁ : G * (1 - e) / 2 ≤ ‖Gamma (1 - s)‖ * ‖sin (π * s / 2)‖ := by
    have := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (1 - e) / 2)
    have := mul_le_mul_of_nonneg_left h₃ (norm_nonneg (Gamma (1 - s)))
    nlinarith
  have k₂ : G * (1 - e) / 8 ≤ ‖Gamma (1 - s)‖ * ‖sin (π * s / 2)‖ * ‖riemannZeta (1 - s)‖ := by
    have := mul_le_mul k₁ h₄ (by norm_num) (by positivity)
    linarith
  have k₃ : ‖riemannZeta s‖ = P / π *
      (‖Gamma (1 - s)‖ * ‖sin (π * s / 2)‖ * ‖riemannZeta (1 - s)‖) := by
    rw [hfe, norm_mul, norm_mul, norm_mul, h₁]
    ring
  have k₄ : P * G * min 1 |s.im| * (3 / (32 * π)) ≤ ‖riemannZeta s‖ := by
    rw [k₃]
    have := mul_le_mul_of_nonneg_left k₂ (by positivity : 0 ≤ P / π)
    have := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ P * G / (8 * π))
    calc P * G * min 1 |s.im| * (3 / (32 * π))
      _ = P * G / (8 * π) * (3 / 4 * min 1 |s.im|) := by field_simp; ring
      _ ≤ P * G / (8 * π) * (1 - e) := by assumption
      _ = P / π * (G * (1 - e) / 8) := by field_simp
      _ ≤ _ := by assumption
  have hm : 0 ≤ P * G * min 1 |s.im| := by positivity
  have hπ := Real.pi_le_four
  calc P * G * min 1 |s.im|
    _ ≤ 48 * (P * G * min 1 |s.im| * (3 / (32 * π))) := by
      rw [show 48 * (P * G * min 1 |s.im| * (3 / (32 * π)))
        = P * G * min 1 |s.im| * (9 / (2 * π)) by field_simp; ring]
      refine le_mul_of_one_le_right hm ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    _ ≤ 48 * ‖riemannZeta s‖ := by gcongr

/-- The function `(2 * π) ^ (-x) * Γ (1 + x)` tends to infinity. -/
theorem tendsto_rpow_neg_mul_Gamma_one_add :
    Tendsto (fun x : ℝ ↦ (2 * π) ^ (-x) * Real.Gamma (1 + x)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (2 * π * Real.exp 3)] with x hx
  have h2π : 0 < 2 * π := by positivity
  have hx₁ : 1 ≤ x := by
    nlinarith [Real.pi_gt_three, Real.add_one_le_exp 3]
  have hx₀ : 0 < x := by linarith
  have hlogx : Real.log (2 * π) + 3 ≤ Real.log x := by
    rw [← Real.log_exp 3, ← Real.log_mul h2π.ne' (Real.exp_pos 3).ne']
    exact Real.log_le_log (by positivity) hx
  have hΓ₀ : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ := Real.mul_log_sub_le_log_Gamma (by linarith : 0 < 1 + x)
  rw [add_sub_cancel_left] at hΓ
  have hl := Real.log_le_log hx₀ (by linarith : x ≤ 1 + x)
  have k : x ≤ Real.log ((2 * π) ^ (-x) * Real.Gamma (1 + x)) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos h2π _).ne' hΓ₀.ne', Real.log_rpow h2π]
    nlinarith [mul_le_mul_of_nonneg_left (hlogx.trans hl) hx₀.le]
  calc id x
    _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x, show id x = x from rfl]
    _ ≤ (2 * π) ^ (-x) * Real.Gamma (1 + x) := by
      rw [← Real.exp_log (mul_pos (Real.rpow_pos_of_pos h2π _) hΓ₀)]
      exact Real.exp_le_exp.2 k
