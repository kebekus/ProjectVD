/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Meromorphic.Complex
public import VD.GammaZeta.CircleAverageHalfPlane
public import VD.GammaZeta.GammaBounds
public import VD.SMT.Deficiency

/-!
# The Nevanlinna Functions of the Complex.Gamma Function

This file computes the Nevanlinna characteristic, the logarithmic counting functions and all
deficiencies of Euler's Gamma function. The Gamma function has no zeros, and its characteristic
function grows like `T(r, Γ) = r * log r / π + O(r)`, while its poles at the non-positive integers
contribute only `N(r, Γ) = O(r)`. In particular, the values `0` and `∞` have deficiency one, all
other values have deficiency zero, and the defect relation is sharp for `Γ`. The file also records
the deficiencies of the exponential function, for which the analogous computation is immediate.

## Main results

- `ValueDistribution.characteristic_Gamma_top_eq_proximity_zero`: `T(r, Γ) = m(r, Γ, 0)`.
- `ValueDistribution.le_proximity_Gamma_top`, `ValueDistribution.characteristic_Gamma_top_le`:
  `r * log r / π - 4 * r ≤ m(r, Γ) ≤ T(r, Γ) ≤ r * log r / π + 5 * r + 4` for `1 ≤ r`.
- `ValueDistribution.logCounting_Gamma_top_le`: `N(r, Γ) ≤ 9 * r + 4` for `1 ≤ r`.
- `ValueDistribution.isBigO_characteristic_Gamma_sub`,
  `ValueDistribution.isEquivalent_characteristic_Gamma`: the asymptotic forms.
- `ValueDistribution.deficiency_Gamma_zero`, `ValueDistribution.deficiency_Gamma_top`,
  `ValueDistribution.deficiency_Gamma_coe`: the deficiencies of `Γ`.
- `ValueDistribution.deficiency_exp_zero`, `ValueDistribution.deficiency_exp_top`: the
  deficiencies of `exp`.

The file also contains elementary asymptotic facts about functions with main term
`r * log r / π`, used again for the Riemann zeta function.
-/

@[expose] public section

/- Project context: Gamma/Zeta work package C, see `VD/GammaZeta/PLAN-GammaZeta.md`, §5. -/

open Asymptotics Complex Filter Metric Topology
open Real hiding Gamma

namespace ValueDistribution

/-!
## Functions with Main Term `r * log r / π`
-/

/-- The function `r * log r / π` tends to infinity. -/
theorem tendsto_mul_log_div_pi_atTop :
    Tendsto (fun r : ℝ ↦ r * Real.log r / π) atTop atTop :=
  (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const Real.pi_pos

/-- The function `r * log r` is big-O of `r * log r / π`. -/
private lemma isBigO_mul_log_mul_log_div_pi :
    (fun r : ℝ ↦ r * Real.log r) =O[atTop] fun r ↦ r * Real.log r / π :=
  IsBigO.of_bound π (Eventually.of_forall fun r ↦ by
    rw [norm_div, Real.norm_of_nonneg Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_ne_zero])

/-- The identity is little-o of `r * log r / π`. -/
theorem isLittleO_id_mul_log_div_pi :
    (id : ℝ → ℝ) =o[atTop] fun r ↦ r * Real.log r / π := by
  have := (isBigO_refl (id : ℝ → ℝ) atTop).mul_isLittleO (Real.isLittleO_const_log_atTop (c := 1))
  simp only [id, mul_one] at this
  exact this.trans_isBigO isBigO_mul_log_mul_log_div_pi

/-- The logarithm is little-o of `r * log r / π`. -/
theorem isLittleO_log_mul_log_div_pi :
    Real.log =o[atTop] fun r ↦ r * Real.log r / π := by
  have := (isLittleO_const_id_atTop (1 : ℝ)).mul_isBigO (isBigO_refl Real.log atTop)
  simp only [one_mul] at this
  exact this.trans_isBigO isBigO_mul_log_mul_log_div_pi

/-- A function that differs from `r * log r / π` by `O(r)` is asymptotically equivalent to it. -/
theorem isEquivalent_mul_log_div_pi_of_isBigO_sub {u : ℝ → ℝ}
    (h : (fun r ↦ u r - r * Real.log r / π) =O[atTop] id) :
    u ~[atTop] fun r ↦ r * Real.log r / π :=
  h.trans_isLittleO isLittleO_id_mul_log_div_pi

/-!
## The Characteristic Function of the Complex.Gamma Function
-/

/-- Continuous functions are circle integrable. -/
private lemma continuous_circleIntegrable {f : ℂ → ℝ} (hf : Continuous f) (r : ℝ) :
    CircleIntegrable f 0 r :=
  hf.continuousOn.circleIntegrable'

/-- The reciprocal of the Gamma function is analytic on the plane. -/
private lemma analyticOnNhd_inv_Gamma : AnalyticOnNhd ℂ Complex.Gamma⁻¹ Set.univ :=
  fun z _ ↦ differentiable_one_div_Gamma.analyticAt z

/-- The logarithmic counting function of the poles of `1 / Γ` vanishes. -/
private lemma logCounting_inv_Gamma_top : logCounting Complex.Gamma⁻¹ ⊤ = 0 := by
  rw [logCounting_top, negPart_eq_zero.2
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg analyticOnNhd_inv_Gamma), map_zero]

/-- The Gamma function has no zeros: its logarithmic counting function for the value zero
vanishes. -/
theorem logCounting_Gamma_zero : logCounting Complex.Gamma 0 = 0 := by
  rw [← logCounting_inv, logCounting_inv_Gamma_top]

/-- The characteristic function of the Gamma function equals the proximity function of the value
zero. -/
theorem characteristic_Gamma_top_eq_proximity_zero {r : ℝ} (hr : r ≠ 0) :
    characteristic Complex.Gamma ⊤ r = proximity Complex.Gamma 0 r := by
  -- The trailing coefficient of `1 / Γ` at the origin is `1`
  have h₁ : meromorphicTrailingCoeffAt Complex.Gamma⁻¹ 0 = 1 := by
    have hg : AnalyticAt ℂ (fun z ↦ (Complex.Gamma (z + 1))⁻¹) 0 :=
      (differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).analyticAt 0
    rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := 1) (by simp)
      (Eventually.of_forall fun z ↦ ?_)]
    · simp
    · simp [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z]
  have h₂ := characteristic_sub_characteristic_inv_of_ne_zero Meromorphic.Gamma.inv hr
  rw [inv_inv, h₁, norm_one, Real.log_one, sub_eq_zero] at h₂
  rw [← h₂, characteristic, Pi.add_apply, logCounting_inv_Gamma_top, Pi.zero_apply, add_zero,
    proximity_inv]

/-- Lower bound for the proximity function of the Gamma function. -/
theorem le_proximity_Gamma_top {r : ℝ} (hr : 1 ≤ r) :
    r * Real.log r / π - 4 * r ≤ proximity Complex.Gamma ⊤ r := by
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hlog' : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  -- The minorant `z ↦ max (re z) 0 * log r - 4 * r`
  have hc' : CircleIntegrable (fun z : ℂ ↦ Real.log r • max z.re 0 - 4 * r) 0 r :=
    (continuous_circleIntegrable (by fun_prop) r)
  calc r * Real.log r / π - 4 * r
    _ = circleAverage (fun z ↦ Real.log r • max z.re 0 - 4 * r) 0 r := by
      have hs : CircleIntegrable (fun z : ℂ ↦ Real.log r • max z.re 0) 0 r :=
        (continuous_circleIntegrable (by fun_prop) r)
      rw [circleAverage_fun_sub hs (circleIntegrable_const _ _ _),
        circleAverage_fun_smul, circleAverage_max_re_zero, circleAverage_const, smul_eq_mul,
        abs_of_nonneg (by linarith)]
      ring
    _ ≤ proximity Complex.Gamma ⊤ r := by
      rw [proximity_top]
      refine circleAverage_mono hc'
        (MeromorphicOn.circleIntegrable_posLog_norm (by fun_prop)) fun z hz ↦ ?_
      rw [abs_of_nonneg (by linarith), mem_sphere_zero_iff_norm] at hz
      rw [smul_eq_mul]
      rcases le_or_gt 1 z.re with h | h
      · rw [max_eq_left (by linarith), mul_comm, ← hz, Real.posLog_apply]
        exact (le_log_norm_Gamma h).trans (le_max_right _ _)
      · have : max z.re 0 * Real.log r ≤ Real.log r :=
          mul_le_of_le_one_left hlog (max_le h.le zero_le_one)
        have := Real.posLog_nonneg (x := ‖Complex.Gamma z‖)
        nlinarith

/-- Upper bound for the characteristic function of the Gamma function. -/
theorem characteristic_Gamma_top_le {r : ℝ} (hr : 1 ≤ r) :
    characteristic Complex.Gamma ⊤ r ≤ r * Real.log r / π + 5 * r + 4 := by
  have hc' : CircleIntegrable (fun z : ℂ ↦ Real.log r • max (-z.re) 0 + (5 * r + 4)) 0 r :=
    (continuous_circleIntegrable (by fun_prop) r)
  rw [characteristic_Gamma_top_eq_proximity_zero (by linarith), ← proximity_inv, proximity_top]
  calc circleAverage (fun z ↦ log⁺ ‖Complex.Gamma⁻¹ z‖) 0 r
    _ ≤ circleAverage (fun z ↦ Real.log r • max (-z.re) 0 + (5 * r + 4)) 0 r := by
      refine circleAverage_mono (MeromorphicOn.circleIntegrable_posLog_norm (by fun_prop))
        hc' fun z hz ↦ ?_
      rw [abs_of_nonneg (by linarith), mem_sphere_zero_iff_norm] at hz
      rw [smul_eq_mul, mul_comm, ← hz, ← add_assoc]
      exact posLog_norm_inv_Gamma_le (hz ▸ hr)
    _ = r * Real.log r / π + 5 * r + 4 := by
      have hs : CircleIntegrable (fun z : ℂ ↦ Real.log r • max (-z.re) 0) 0 r :=
        (continuous_circleIntegrable (by fun_prop) r)
      rw [circleAverage_fun_add hs (circleIntegrable_const _ _ _),
        circleAverage_fun_smul, circleAverage_max_neg_re_zero, circleAverage_const, smul_eq_mul,
        abs_of_nonneg (by linarith)]
      ring

/-- Upper bound for the logarithmic counting function of the poles of the Gamma function. -/
theorem logCounting_Gamma_top_le {r : ℝ} (hr : 1 ≤ r) :
    logCounting Complex.Gamma ⊤ r ≤ 9 * r + 4 := by
  have h₁ := characteristic_Gamma_top_le hr
  have h₂ := le_proximity_Gamma_top hr
  rw [characteristic, Pi.add_apply] at h₁
  linarith

/-- The characteristic function of the Gamma function is `r * log r / π + O(r)`. -/
theorem isBigO_characteristic_Gamma_sub :
    (fun r ↦ characteristic Complex.Gamma ⊤ r - r * Real.log r / π) =O[atTop] id := by
  refine IsBigO.of_bound 9 ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  have h₁ := characteristic_Gamma_top_le hr
  have h₂ := le_proximity_Gamma_top hr
  have h₃ : 0 ≤ logCounting Complex.Gamma ⊤ r := logCounting_nonneg hr
  rw [characteristic, Pi.add_apply] at h₁ ⊢
  rw [Real.norm_eq_abs, id, Real.norm_of_nonneg (by linarith), abs_le]
  constructor <;> linarith

/-- The characteristic function of the Gamma function is asymptotically equivalent to
`r * log r / π`. -/
theorem isEquivalent_characteristic_Gamma :
    characteristic Complex.Gamma ⊤ ~[atTop] fun r ↦ r * Real.log r / π :=
  isEquivalent_mul_log_div_pi_of_isBigO_sub isBigO_characteristic_Gamma_sub

/-!
## The Deficiencies of the Complex.Gamma Function
-/

/-- The characteristic function of the Gamma function tends to infinity. -/
private lemma tendsto_characteristic_Gamma :
    Tendsto (characteristic Complex.Gamma ⊤) atTop atTop :=
  isEquivalent_characteristic_Gamma.symm.tendsto_atTop tendsto_mul_log_div_pi_atTop

/-- The value zero has deficiency one for the Gamma function. -/
theorem deficiency_Gamma_zero : deficiency Complex.Gamma 0 = 1 :=
  deficiency_eq_one_of_logCounting_eq_zero Meromorphic.Gamma tendsto_characteristic_Gamma
    logCounting_Gamma_zero

/-- The value `∞` has deficiency one for the Gamma function. -/
theorem deficiency_Gamma_top : deficiency Complex.Gamma ⊤ = 1 := by
  rw [deficiency_eq_one_sub_limsup Meromorphic.Gamma tendsto_characteristic_Gamma]
  -- `N(r, Γ) = O(r)` and `r = o(T(r, Γ))`
  have hN : logCounting Complex.Gamma ⊤ =O[atTop] id :=
    IsBigO.of_bound 13 ((eventually_ge_atTop 1).mono fun r hr ↦ by
      have := logCounting_Gamma_top_le hr
      rw [Real.norm_of_nonneg (logCounting_nonneg hr), id, Real.norm_of_nonneg (by linarith)]
      linarith)
  have := (hN.trans_isLittleO (isLittleO_id_mul_log_div_pi.trans_isBigO
    isEquivalent_characteristic_Gamma.symm.isBigO)).tendsto_div_nhds_zero
  rw [this.limsup_eq, sub_zero]

/-- All values other than `0` and `∞` have deficiency zero for the Gamma function. -/
theorem deficiency_Gamma_coe {a : ℂ} (ha : a ≠ 0) : deficiency Complex.Gamma a = 0 := by
  have hlog : Real.log =o[atTop] characteristic Complex.Gamma ⊤ :=
    isLittleO_log_mul_log_div_pi.trans_isBigO isEquivalent_characteristic_Gamma.symm.isBigO
  have h := sum_deficiency_le Meromorphic.Gamma hlog {0, ⊤, (a : WithTop ℂ)}
  have h₀ : (a : WithTop ℂ) ≠ 0 := by exact_mod_cast ha
  rw [Finset.sum_insert (by simp [h₀.symm]), Finset.sum_pair WithTop.top_ne_coe,
    deficiency_Gamma_zero, deficiency_Gamma_top] at h
  linarith [deficiency_nonneg (a := (a : WithTop ℂ)) Meromorphic.Gamma tendsto_characteristic_Gamma]

/-!
## The Deficiencies of the Exponential Function
-/

/-- The characteristic function of the exponential function tends to infinity. -/
private lemma tendsto_characteristic_exp :
    Tendsto (characteristic Complex.exp ⊤) atTop atTop := by
  have : characteristic Complex.exp ⊤ = fun r ↦ |r| / π := funext fun _ ↦ characteristic_exp_top
  rw [this]
  exact tendsto_abs_atTop_atTop.atTop_div_const Real.pi_pos

/-- The value zero has deficiency one for the exponential function. -/
theorem deficiency_exp_zero : deficiency Complex.exp 0 = 1 := by
  refine deficiency_eq_one_of_logCounting_eq_zero (fun z ↦ analyticAt_cexp.meromorphicAt)
    tendsto_characteristic_exp ?_
  rw [← logCounting_inv, logCounting_top, negPart_eq_zero.2
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg fun z _ ↦ analyticAt_cexp.inv (exp_ne_zero z)),
    map_zero]

/-- The value `∞` has deficiency one for the exponential function. -/
theorem deficiency_exp_top : deficiency Complex.exp ⊤ = 1 :=
  deficiency_eq_one_of_logCounting_eq_zero (fun z ↦ analyticAt_cexp.meromorphicAt)
    tendsto_characteristic_exp (by
      rw [logCounting_top, negPart_eq_zero.2 (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        fun z _ ↦ analyticAt_cexp), map_zero])

end ValueDistribution
