/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import VD.GammaZeta.GammaCharacteristic
public import VD.GammaZeta.ZetaGrowth
public import VD.LLD.LogDerivEstimates

/-!
# The Nevanlinna Functions of the Riemann Zeta Function

This file computes the Nevanlinna characteristic function of the Riemann zeta function,
`T(r, ζ) = r * log r / π + O(r)`, and its consequences for the poles and zeros. The main term
is produced by the factor `Γ (1 - s)` of the functional equation in the left half-plane; the
Riemann–von Mangoldt formula is not used. The single, simple pole at `s = 1` contributes
`N(r, ζ) = log r`, so the value `∞` has deficiency one.

## Main results

- `meromorphic_riemannZeta`, `meromorphicOrderAt_riemannZeta_one`: `ζ` is meromorphic on the
  plane, with a simple pole at `1`.
- `ValueDistribution.logCounting_riemannZeta_top`: `N(r, ζ) = log r` for `1 ≤ r`.
- `ValueDistribution.le_proximity_riemannZeta_top`,
  `ValueDistribution.exists_characteristic_riemannZeta_top_le`: explicit lower and upper bounds
  for `m(r, ζ)` and `T(r, ζ)`.
- `ValueDistribution.isBigO_characteristic_riemannZeta_sub`,
  `ValueDistribution.isEquivalent_characteristic_riemannZeta`:
  `T(r, ζ) = r * log r / π + O(r)`.
- `ValueDistribution.deficiency_riemannZeta_top`: the value `∞` has deficiency one.
- `ValueDistribution.exists_logCounting_riemannZeta_zero_le`: the Jensen bound
  `N(r, ζ, 0) ≤ r * log r / π + O(r)` for the zeros of `ζ`.
-/

@[expose] public section

/- Project context: Gamma/Zeta work package E, see `VD/GammaZeta/PLAN-GammaZeta.md`, §7. -/

open Asymptotics Complex Filter Metric Topology
open Real hiding Gamma

/-!
## Meromorphy
-/

/-- The Riemann zeta function is meromorphic on the plane. -/
theorem meromorphic_riemannZeta : Meromorphic riemannZeta := by
  intro z
  rcases eq_or_ne z 1 with rfl | hz
  · have h₁ : MeromorphicAt riemannZeta₁ 1 :=
      (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
    refine MeromorphicAt.congr (f := fun s ↦ (s - 1)⁻¹ * riemannZeta₁ s)
      (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).fun_mul h₁) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (riemannZeta_eq_inv_sub_mul hs).symm
  · exact (analyticOn_riemannZeta z hz).meromorphicAt

/-- The Riemann zeta function has a simple pole at `1`. -/
theorem meromorphicOrderAt_riemannZeta_one : meromorphicOrderAt riemannZeta 1 = -1 := by
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) by rfl,
    meromorphicOrderAt_eq_int_iff (meromorphic_riemannZeta 1)]
  refine ⟨riemannZeta₁, differentiable_riemannZeta₁.analyticAt 1, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [riemannZeta_eq_inv_sub_mul hs, zpow_neg_one, smul_eq_mul]

namespace ValueDistribution

/-!
## Poles
-/

/-- The pole divisor of the Riemann zeta function is the point `1`, with multiplicity one. -/
private lemma negPart_divisor_riemannZeta :
    (MeromorphicOn.divisor riemannZeta Set.univ)⁻ = Function.locallyFinsuppWithin.single 1 1 := by
  ext z
  rw [Function.locallyFinsuppWithin.negPart_apply,
    MeromorphicOn.divisor_apply meromorphic_riemannZeta.meromorphicOn (Set.mem_univ z),
    Function.locallyFinsuppWithin.single_apply]
  rcases eq_or_ne z 1 with rfl | hz
  · simp [meromorphicOrderAt_riemannZeta_one]
  · have h := (analyticOn_riemannZeta z hz).meromorphicOrderAt_nonneg
    simp only [hz, ↓reduceIte, negPart_eq_zero]
    cases h' : meromorphicOrderAt riemannZeta z with
    | top => simp
    | coe n =>
      rw [h'] at h
      simpa using h

/-- The logarithmic counting function of the poles of the Riemann zeta function is `log r`. -/
theorem logCounting_riemannZeta_top {r : ℝ} (hr : 1 ≤ r) :
    logCounting riemannZeta ⊤ r = Real.log r := by
  rw [logCounting_top, negPart_divisor_riemannZeta,
    Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by simpa using hr)]
  simp

/-!
## The Characteristic Function
-/

/-- Continuous functions are circle integrable. -/
private lemma continuous_circleIntegrable {f : ℂ → ℝ} (hf : Continuous f) (r : ℝ) :
    CircleIntegrable f 0 r :=
  hf.continuousOn.circleIntegrable'

/-- The pointwise minorant used for the lower bound of the proximity function. -/
private lemma minorant_le_posLog_norm_riemannZeta {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : ‖z‖ = r)
    (hz' : z ≠ -r) :
    Real.log r * max (-z.re) 0 - (4 * r + 6 + Real.log r) + Real.log |z.im|
      ≤ log⁺ ‖riemannZeta z‖ := by
  have hL : 0 ≤ Real.log r := Real.log_nonneg hr
  have hL' : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hrσ : |z.re| ≤ r := hz ▸ abs_re_le_norm z
  have hrt : |z.im| ≤ r := hz ▸ abs_im_le_norm z
  have hlogt : Real.log |z.im| ≤ Real.log r := by
    rcases eq_or_ne z.im 0 with h | h
    · simp [h, hL]
    · exact Real.log_le_log (abs_pos.2 h) hrt
  rcases le_or_gt z.re (-1) with hσ | hσ
  swap
  · -- Away from the left half-plane, the minorant is negative
    have : Real.log r * max (-z.re) 0 ≤ Real.log r :=
      mul_le_of_le_one_right hL (max_le (by linarith) zero_le_one)
    have := Real.posLog_nonneg (x := ‖riemannZeta z‖)
    linarith
  refine le_trans ?_ (le_max_right _ _ : Real.log ‖riemannZeta z‖ ≤ log⁺ ‖riemannZeta z‖)
  -- In the left half-plane, use the lower bound for `ζ` from the functional equation
  set a := -z.re with ha
  have ha₁ : 1 ≤ a := by linarith
  have har : a ≤ r := by linarith [neg_abs_le z.re]
  have ht : z.im ≠ 0 := by
    intro h
    apply hz'
    have hsq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      rw [← hz, ← normSq_eq_norm_sq, normSq_apply]
      ring
    rw [h] at hsq
    have : z.re = -r := by nlinarith
    exact Complex.ext (by simp [this]) (by simp [h])
  have hD := rpow_mul_Gamma_mul_min_le_norm_riemannZeta hσ
  have h2π : 0 < 2 * π := by positivity
  have hP : 0 < (2 * π) ^ z.re := Real.rpow_pos_of_pos h2π _
  have hG : 0 < Real.Gamma (1 - z.re) := Real.Gamma_pos_of_pos (by linarith)
  have hm : 0 < min 1 |z.im| := lt_min one_pos (abs_pos.2 ht)
  have hζ : 0 < ‖riemannZeta z‖ := by
    have := mul_pos (mul_pos hP hG) hm
    linarith
  -- Logarithm of the lower bound
  have k₁ : Real.log ((2 * π) ^ z.re * Real.Gamma (1 - z.re) * min 1 |z.im|) - Real.log 48
      ≤ Real.log ‖riemannZeta z‖ := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by positivity) hm.ne', Real.log_mul hP.ne' hG.ne', Real.log_rpow h2π] at k₁
  -- `log Γ (1 + a) ≥ a * log r - r - 1`
  have k₂ : a * Real.log r - r - 1 ≤ Real.log (Real.Gamma (1 - z.re)) := by
    have h₁ := Real.mul_log_sub_le_log_Gamma (by linarith : 0 < 1 - z.re)
    have h₂ := Real.log_le_log (by linarith) (by linarith : a ≤ 1 - z.re)
    have h₃ : a * Real.log r - a * Real.log a ≤ r - a := by
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < r) (by linarith : 0 < a))
      rw [Real.log_div (by linarith) (by linarith)] at this
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ a)
      rwa [mul_sub, mul_sub, mul_div_cancel₀ _ (by linarith), mul_one] at this
    rw [show 1 - z.re - 1 = a by ring] at h₁
    nlinarith [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ a)]
  -- `re z * log (2 * π) ≥ -3 * r`
  have k₃ : -(3 * r) ≤ z.re * Real.log (2 * π) := by
    have hl : Real.log (2 * π) ≤ 3 := by
      have : Real.log (2 * π) ≤ Real.log (2 ^ 3) :=
        Real.log_le_log h2π (by nlinarith [Real.pi_le_four])
      rw [Real.log_pow] at this
      push_cast at this
      linarith [Real.log_two_lt_d9]
    have hl₀ : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    nlinarith [mul_le_mul har hl hl₀ (by linarith)]
  -- `log (min 1 |im z|) ≥ log |im z| - log r`
  have k₄ : Real.log |z.im| - Real.log r ≤ Real.log (min 1 |z.im|) := by
    rw [← Real.log_div (abs_pos.2 ht).ne' (by linarith)]
    refine Real.log_le_log (div_pos (abs_pos.2 ht) (by linarith)) (le_min ?_ ?_)
    · rw [div_le_one (by linarith)]
      exact hrt
    · exact div_le_self (abs_nonneg _) hr
  -- `log 48 ≤ 5`
  have k₅ : Real.log 48 ≤ 5 := by
    have : Real.log 48 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith [Real.log_two_lt_d9]
  rw [max_eq_left (by linarith)]
  linarith

/-- Lower bound for the proximity function of the Riemann zeta function. -/
theorem le_proximity_riemannZeta_top {r : ℝ} (hr : 1 ≤ r) :
    r * Real.log r / π - 4 * r - 7 ≤ proximity riemannZeta ⊤ r := by
  have hr₀ : r ≠ 0 := by linarith
  have h₁ : CircleIntegrable (fun z : ℂ ↦ Real.log r • max (-z.re) 0) 0 r :=
    continuous_circleIntegrable (by fun_prop) r
  have h₂ : CircleIntegrable (fun z : ℂ ↦ Real.log r • max (-z.re) 0 - (4 * r + 6 + Real.log r))
      0 r :=
    continuous_circleIntegrable (by fun_prop) r
  have h₃ := circleIntegrable_log_abs_im r
  calc r * Real.log r / π - 4 * r - 7
    _ ≤ circleAverage (fun z ↦ Real.log r • max (-z.re) 0 - (4 * r + 6 + Real.log r)
          + Real.log |z.im|) 0 r := by
      rw [circleAverage_fun_add h₂ h₃, circleAverage_fun_sub h₁ (circleIntegrable_const _ _ _),
        circleAverage_fun_smul, circleAverage_max_neg_re_zero, circleAverage_const,
        circleAverage_log_abs_im hr₀, smul_eq_mul, abs_of_nonneg (by linarith)]
      have : Real.log r * (r / π) = r * Real.log r / π := by ring
      linarith [Real.log_two_lt_d9]
    _ ≤ proximity riemannZeta ⊤ r := by
      rw [proximity_top]
      refine circleAverage_mono_codiscreteWithin hr₀ (h₂.add h₃)
        (MeromorphicOn.circleIntegrable_posLog_norm
          (meromorphic_riemannZeta.meromorphicOn.mono_set (Set.subset_univ _))) ?_
      filter_upwards [compl_singleton_mem_codiscreteWithin (-(r : ℂ)),
        self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with z hz₁ hz₂
      rw [abs_of_nonneg (by linarith), mem_sphere_zero_iff_norm] at hz₂
      exact minorant_le_posLog_norm_riemannZeta hr hz₂ hz₁

/-- Upper bound for the characteristic function of the Riemann zeta function. -/
theorem exists_characteristic_riemannZeta_top_le :
    ∃ A, ∀ r : ℝ, 3 ≤ r → characteristic riemannZeta ⊤ r ≤ r * Real.log r / π + A * r := by
  obtain ⟨A, hA⟩ := exists_posLog_norm_riemannZeta_le
  refine ⟨A + 1, fun r hr ↦ ?_⟩
  have h₁ : CircleIntegrable (fun z : ℂ ↦ Real.log r • max (-z.re) 0) 0 r :=
    continuous_circleIntegrable (by fun_prop) r
  have h₂ : CircleIntegrable (fun z : ℂ ↦ Real.log r • max (-z.re) 0 + A * r) 0 r :=
    continuous_circleIntegrable (by fun_prop) r
  have hm : proximity riemannZeta ⊤ r ≤ r * Real.log r / π + A * r := by
    rw [proximity_top]
    calc circleAverage (fun z ↦ log⁺ ‖riemannZeta z‖) 0 r
      _ ≤ circleAverage (fun z ↦ Real.log r • max (-z.re) 0 + A * r) 0 r := by
        refine circleAverage_mono (MeromorphicOn.circleIntegrable_posLog_norm
          (meromorphic_riemannZeta.meromorphicOn.mono_set (Set.subset_univ _))) h₂ fun z hz ↦ ?_
        rw [abs_of_nonneg (by linarith), mem_sphere_zero_iff_norm] at hz
        rw [smul_eq_mul, mul_comm, ← hz]
        exact hA z (hz ▸ hr)
      _ = r * Real.log r / π + A * r := by
        rw [circleAverage_fun_add h₁ (circleIntegrable_const _ _ _), circleAverage_fun_smul,
          circleAverage_max_neg_re_zero, circleAverage_const, smul_eq_mul,
          abs_of_nonneg (by linarith)]
        ring
  rw [characteristic, Pi.add_apply, logCounting_riemannZeta_top (by linarith)]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r)]

/-- The characteristic function of the Riemann zeta function is `r * log r / π + O(r)`. -/
theorem isBigO_characteristic_riemannZeta_sub :
    (fun r ↦ characteristic riemannZeta ⊤ r - r * Real.log r / π) =O[atTop] id := by
  obtain ⟨A, hA⟩ := exists_characteristic_riemannZeta_top_le
  refine IsBigO.of_bound (|A| + 11) ((eventually_ge_atTop 3).mono fun r hr ↦ ?_)
  have h₁ := hA r hr
  have h₂ := le_proximity_riemannZeta_top (by linarith : 1 ≤ r)
  have h₃ := proximity_le_characteristic (f := riemannZeta) (a := ⊤) (by linarith : 1 ≤ r)
  have h₄ : A * r ≤ |A| * r := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h₅ : 0 ≤ |A| * r := by positivity
  rw [Real.norm_eq_abs, id, Real.norm_of_nonneg (by linarith), abs_le]
  constructor <;> nlinarith

/-- The characteristic function of the Riemann zeta function is asymptotically equivalent to
`r * log r / π`. -/
theorem isEquivalent_characteristic_riemannZeta :
    characteristic riemannZeta ⊤ ~[atTop] fun r ↦ r * Real.log r / π :=
  isEquivalent_mul_log_div_pi_of_isBigO_sub isBigO_characteristic_riemannZeta_sub

/-!
## Deficiency of `∞` and the Zeros
-/

/-- The value `∞` has deficiency one for the Riemann zeta function. -/
theorem deficiency_riemannZeta_top : deficiency riemannZeta ⊤ = 1 := by
  have hT : Tendsto (characteristic riemannZeta ⊤) atTop atTop :=
    isEquivalent_characteristic_riemannZeta.symm.tendsto_atTop tendsto_mul_log_div_pi_atTop
  rw [deficiency_eq_one_sub_limsup meromorphic_riemannZeta hT]
  have hN : logCounting riemannZeta ⊤ =o[atTop] characteristic riemannZeta ⊤ :=
    (isLittleO_log_mul_log_div_pi.trans_isBigO
      isEquivalent_characteristic_riemannZeta.symm.isBigO).congr'
      ((eventually_ge_atTop 1).mono fun r hr ↦ (logCounting_riemannZeta_top hr).symm)
      EventuallyEq.rfl
  rw [hN.tendsto_div_nhds_zero.limsup_eq, sub_zero]

/-- The Jensen bound for the zeros of the Riemann zeta function:
`N(r, ζ, 0) ≤ r * log r / π + O(r)`. -/
theorem exists_logCounting_riemannZeta_zero_le :
    ∃ C, ∀ᶠ r in atTop, logCounting riemannZeta 0 r ≤ r * Real.log r / π + C * r := by
  obtain ⟨A, hA⟩ := exists_characteristic_riemannZeta_top_le
  set c := max |Real.log ‖riemannZeta 0‖|
    |Real.log ‖meromorphicTrailingCoeffAt riemannZeta 0‖|
  refine ⟨A + c, (eventually_ge_atTop 3).mono fun r hr ↦ ?_⟩
  have h₁ := hA r hr
  have h₂ := characteristic_sub_characteristic_inv_le meromorphic_riemannZeta (R := r)
  have h₃ : logCounting riemannZeta 0 r ≤ characteristic riemannZeta⁻¹ ⊤ r := by
    rw [← logCounting_inv]
    exact logCounting_le_characteristic
  have h₄ : c ≤ c * r := le_mul_of_one_le_right (le_max_of_le_left (abs_nonneg _)) (by linarith)
  rw [abs_le] at h₂
  linarith [h₂.1]

end ValueDistribution
