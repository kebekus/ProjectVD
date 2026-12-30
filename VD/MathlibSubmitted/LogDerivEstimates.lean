/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogDerivLemma
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Integrals.CircleAverageRpow

/-!
# Estimates for the Two-Radius Bound — LLD work package C4, general part

See `VD/LLD/PLAN-LogarithmicDerivative.md`, §5.

This file collects the general-interest lemmas on which the two-radius estimate for the Lemma on
the Logarithmic Derivative (`VD/LLD/LogDerivTwoRadius.lean`) rests. None of them mentions
`logDeriv`. They are grouped by Mathlib target file.

## Main results

- `CircleIntegrable.norm`, `circleAverage_mono_codiscreteWithin`: circle averages respect
  inequalities that hold away from a discrete subset of the circle.
- `ValueDistribution.proximity_add_proximity_inv_eq_circleAverage`: `m(r, f) + m(r, 1/f)` is the
  circle average of `|log ‖f‖|`, the companion of `proximity_sub_proximity_inv_eq_circleAverage`.
- `ValueDistribution.proximity_le_characteristic`,
  `ValueDistribution.logCounting_le_characteristic`: both summands of the characteristic function
  are bounded by it.
- `Function.locallyFinsuppWithin.abs_apply`: the absolute value of a function with locally finite
  support is computed pointwise.
- `ValueDistribution.finsum_abs_divisor_ball_mul_log_le`: the zeros and poles of `f` in a ball,
  counted with multiplicity and weighted by `log (R / ρ)`, are bounded by `N(R, 0) + N(R, ∞)`.
- `Real.circleAverage_posLog_le_posLog_circleAverage'`: Jensen's inequality for circle averages of
  `log⁺`, for circles with arbitrary center.
- `circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub`, the **exponent-`1/2` trick**: if
  `‖F‖` is bounded on a circle by a constant plus a finite sum of simple poles `m a / ‖· - a‖`,
  then the circle average of `log⁺ ‖F‖` depends only logarithmically on the total weight
  `∑ a ∈ s, m a`.

## Upstreaming plan

Status (2026-12-27): the material is prepared as one Mathlib PR on the branch
`kebekus/logDerivEstimates` of `../mathlib4`, based on Mathlib `a9967060a1`. The PR adds about 190
lines to seven existing Mathlib files and creates no new file. Every declaration was type-checked
in the context of its target file.

Where the declarations go, in import order:

1. `CircleIntegrable.norm` → `Mathlib/MeasureTheory/Integral/CircleIntegral.lean`, directly
   before `CircleIntegrable.abs`. Not after it: the open PR #46467 inserts
   `CircleIntegrable.ofReal` there. The new name changes what `hf.norm` means for
   `hf : CircleIntegrable f c R`: it used to unfold to `IntervalIntegrable.norm`. One proof in the
   same file (`hasSum_two_pi_I_cauchyPowerSeries_integral`) relied on that and now says
   `IntervalIntegrable.norm hf`.
2. `circleAverage_mono_codiscreteWithin` → `Mathlib/MeasureTheory/Integral/CircleAverage.lean`,
   section "Inequalities", after `circleAverage_mono`. The file's `namespace Real` turns the name
   into `Real.circleAverage_mono_codiscreteWithin`.
3. `Function.locallyFinsuppWithin.abs_apply` → `Mathlib/Topology/LocallyFinsupp.lean`, section
   `Lattice`, after `negPart_apply`.
4. `proximity_add_proximity_inv_eq_circleAverage` →
   `Mathlib/Analysis/Complex/ValueDistribution/Proximity/Basic.lean`, after
   `proximity_sub_proximity_inv_eq_circleAverage`.
5. `finsum_abs_divisor_ball_le_finsum_toClosedBall`, `finsum_abs_divisor_ball_mul_log_le` →
   `Mathlib/Analysis/Complex/ValueDistribution/LogCounting/Basic.lean`, at the end of the section
   "Elementary Properties of the Logarithmic Counting Function".
6. `proximity_le_characteristic`, `logCounting_le_characteristic` →
   `Mathlib/Analysis/Complex/ValueDistribution/CharacteristicFunction.lean`, after
   `characteristic_nonneg`.
7. `Mathlib/Analysis/Complex/ValueDistribution/LogDerivLemma.lean`:
   - `CircleIntegrable.log_one_add'` and `Real.circleAverage_posLog_le_posLog_circleAverage'` are
     not new declarations. They generalize the Mathlib lemmas of the same name without the prime
     from center `0` to an arbitrary center `c`. Upstream, the two existing statements are
     generalized in place; the proofs are unchanged.
   - `circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub` goes into a new section at the end
     of the file. Its proof needs the imports `Mathlib.Analysis.MeanInequalitiesPow` and
     `Mathlib.Analysis.SpecialFunctions.Integrals.CircleAverageRpow`.

Adaptations when copying into Mathlib:

- Drop every binder that the `variable` block of the target file declares, for instance
  `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a : WithTop E}` in
  `CharacteristicFunction.lean`.
- Do not copy this file's `@[expose] public section`; the target files keep their own section
  headers.
- The PR description says that `circleAverage_mono_codiscreteWithin` is deliberately not tagged
  `@[gcongr]`, although `circleAverage_mono` is: its hypotheses `R ≠ 0` and
  `f₁ ≤ᶠ[codiscreteWithin (sphere c |R|)] f₂` are not side goals that `gcongr` can discharge.

Once the PR is open, this file moves to `VD/MathlibSubmitted/` and is frozen. After the merge it is
deleted: its importers then import the Mathlib files, and
`Real.circleAverage_posLog_le_posLog_circleAverage'` loses its prime.
-/

@[expose] public section

open Filter Function MeromorphicOn Metric Real Set

/-!
## Circle Averages
-/

/-- If `f` is circle integrable, then so is `‖f ·‖`. Analogue of `IntervalIntegrable.norm`. -/
@[fun_prop]
protected theorem CircleIntegrable.norm {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {c : ℂ}
    {R : ℝ} (hf : CircleIntegrable f c R) :
    CircleIntegrable (‖f ·‖) c R :=
  IntervalIntegrable.norm hf

/-- Circle averages respect inequalities that hold away from a discrete subset of the circle.
Compare `circleAverage_mono`, which requires the inequality everywhere on the circle. -/
theorem circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hf₁ : CircleIntegrable f₁ c R) (hf₂ : CircleIntegrable f₂ c R)
    (h : f₁ ≤ᶠ[codiscreteWithin (sphere c |R|)] f₂) (hR : R ≠ 0) :
    circleAverage f₁ c R ≤ circleAverage f₂ c R := by
  rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
  gcongr
  exact intervalIntegral.integral_mono_ae_restrict (by positivity) hf₁ hf₂
    (ae_restrict_le_codiscreteWithin measurableSet_Icc
      (codiscreteWithin_mono (subset_univ _) (tendsto_circleMap_codiscrete_codiscreteWithin hR h)))

/-!
## Functions with Locally Finite Support
-/

namespace Function.locallyFinsuppWithin

/-- The absolute value of a function with locally finite support is computed pointwise. -/
@[simp] lemma abs_apply {X Y : Type*} [TopologicalSpace X] {U : Set X} [Lattice Y]
    [AddCommGroup Y] (a : locallyFinsuppWithin U Y) (x : X) :
    |a| x = |a x| := rfl

end Function.locallyFinsuppWithin

/-!
## Value Distribution: Elementary Comparisons
-/

namespace ValueDistribution

/-- The sum of the proximity functions of `f` and `f⁻¹` for the value `⊤` is the circle average of
`|log ‖f ·‖|`. Companion of `proximity_sub_proximity_inv_eq_circleAverage`. -/
theorem proximity_add_proximity_inv_eq_circleAverage {f : ℂ → ℂ} (hf : Meromorphic f) :
    proximity f ⊤ + proximity f⁻¹ ⊤ = circleAverage (|log ‖f ·‖|) 0 := by
  ext R
  rw [Pi.add_apply, proximity_top, proximity_top, ← circleAverage_add
    hf.meromorphicOn.circleIntegrable_posLog_norm hf.inv.meromorphicOn.circleIntegrable_posLog_norm]
  simp [Pi.add_def, abs_log_eq_posLog_add_posLog_inv]

/-- For `1 ≤ r`, the proximity function is bounded by the characteristic function. -/
theorem proximity_le_characteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : WithTop E} {r : ℝ} (hr : 1 ≤ r) :
    proximity f a r ≤ characteristic f a r :=
  le_add_of_nonneg_right (logCounting_nonneg hr)

/-- The logarithmic counting function is bounded by the characteristic function. -/
theorem logCounting_le_characteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : WithTop E} {r : ℝ} :
    logCounting f a r ≤ characteristic f a r :=
  le_add_of_nonneg_left (proximity_nonneg r)

/-!
## Counting Zeros and Poles in a Ball
-/

open Function.locallyFinsuppWithin in
/-- The zeros and poles of a meromorphic function `f` in the open ball `ball 0 ρ`, counted with
multiplicity, are bounded by the total mass of the divisor `|D|` in the closed ball, where `D` is
the divisor of `f` on the whole space. -/
theorem finsum_abs_divisor_ball_le_finsum_toClosedBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {ρ : ℝ}
    (hf : Meromorphic f) :
    ∑ᶠ z, (|divisor f (ball 0 ρ) z| : ℝ) ≤ ∑ᶠ z, (toClosedBall ρ |divisor f univ| z : ℝ) := by
  refine finsum_le_finsum ?_ ?_ fun z ↦ ?_
  · exact hf.meromorphicOn.divisor_ball_support_finite.subset fun z hz ↦ by simpa using hz
  · exact (finiteSupport (toClosedBall ρ |divisor f univ|) (isCompact_closedBall 0 |ρ|)).subset
      fun z hz ↦ by simpa using hz
  · rw [← hf.meromorphicOn.divisor_restrict (subset_univ _), toClosedBall_apply,
      locallyFinsuppWithin.restrict_apply, locallyFinsuppWithin.restrict_apply]
    split_ifs with h₁ h₂
    · simp
    · exact absurd
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_abs_self ρ)) h₁) h₂
    · simp
    · simp

open Function.locallyFinsuppWithin in
/-- The zeros and poles of a meromorphic function `f` in `ball 0 ρ`, counted with multiplicity and
weighted by `log (R / ρ)`, are bounded by the logarithmic counting functions of `f` for the values
`0` and `⊤` at any larger radius `R`. This is
`Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting`, applied to the divisor `|D|`, where
`D` is the divisor of `f` on the plane. -/
theorem finsum_abs_divisor_ball_mul_log_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {ρ R : ℝ} (hf : Meromorphic f) (hρ : 1 ≤ ρ) (hρR : ρ < R) :
    (∑ᶠ z, (|divisor f (ball 0 ρ) z| : ℝ)) * log (R / ρ)
      ≤ logCounting f 0 R + logCounting f ⊤ R := by
  have hlog₀ : 0 ≤ log (R / ρ) := log_nonneg ((one_le_div₀ (by linarith)).2 hρR.le)
  calc (∑ᶠ z, (|divisor f (ball 0 ρ) z| : ℝ)) * log (R / ρ)
      ≤ (∑ᶠ z, (toClosedBall ρ |divisor f univ| z : ℝ)) * log (R / ρ) := by
        gcongr
        exact finsum_abs_divisor_ball_le_finsum_toClosedBall hf
    _ ≤ locallyFinsuppWithin.logCounting |divisor f univ| R :=
        sum_toClosedBall_le_logCounting (abs_nonneg _) hρ hρR
    _ = logCounting f 0 R + logCounting f ⊤ R := by
        rw [← posPart_add_negPart (divisor f univ), map_add, logCounting_zero, logCounting_top]
        rfl

end ValueDistribution

/-!
## Jensen's Inequality for Circles with Arbitrary Center
-/

/-- Variant of `CircleIntegrable.log_one_add` for circles with arbitrary center: if `u` is circle
integrable and nonnegative on the circle, then `log (1 + u)` is circle integrable. -/
lemma CircleIntegrable.log_one_add' {u : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (h₀ : ∀ z ∈ sphere c |r|, 0 ≤ u z) (hu : CircleIntegrable u c r) :
    CircleIntegrable (fun z ↦ log (1 + u z)) c r := by
  apply IntervalIntegrable.mono_fun (IntervalIntegrable.abs hu)
  · apply AEMeasurable.aestronglyMeasurable
    exact measurable_log.comp_aemeasurable
      (aemeasurable_const.add (intervalIntegrable_iff.1 hu).aemeasurable)
  · filter_upwards with θ
    have h₁ : 0 ≤ u (circleMap c r θ) := h₀ _ (circleMap_mem_sphere' c r θ)
    simp only [norm_eq_abs, abs_abs]
    grw [abs_of_nonneg (log_nonneg (by linarith)), abs_of_nonneg h₁,
      log_one_add_le_self (by linarith)]

/-- Variant of `Real.circleAverage_posLog_le_posLog_circleAverage` for circles with arbitrary
center: for a nonnegative circle-integrable function `u`, the circle average of `log⁺ u` is at most
`log⁺` of the circle average, up to an additive constant `log 2`. -/
theorem Real.circleAverage_posLog_le_posLog_circleAverage' {u : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (h₀ : ∀ z ∈ sphere c |r|, 0 ≤ u z) (hu : CircleIntegrable u c r) :
    circleAverage (log⁺ ∘ u) c r ≤ log⁺ (circleAverage u c r) + log 2 := by
  have hInt : CircleIntegrable (fun z ↦ log (1 + u z)) c r := hu.log_one_add' h₀
  grw [circleAverage_mono hu.posLog_comp hInt (fun z hz ↦ posLog_le_log_one_add (h₀ z hz)),
    ← log_one_add_le_posLog, circleAverage_eq_intervalAverage, circleAverage_eq_intervalAverage]
  have hConcave : ConcaveOn ℝ (Ici 0) (fun x ↦ log (1 + x)) :=
    (strictConcaveOn_log_one_add.subset (Ici_subset_Ioi.2 neg_one_lt_zero)
      (convex_Ici 0)).concaveOn
  exact hConcave.le_map_set_average
    (ContinuousOn.log (by fun_prop) (by grind))
    isClosed_Ici (by simp [uIoc_of_le two_pi_pos.le, pi_pos])
    measure_uIoc_lt_top.ne
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
      fun θ _ ↦ h₀ _ (circleMap_mem_sphere' c r θ))
    (intervalIntegrable_iff.1 hu) (intervalIntegrable_iff.1 hInt)

/-!
## The Exponent-`1/2` Trick
-/

/-- **The exponent-`1/2` trick.** Let `F` be a function whose norm is bounded, away from a discrete
subset of the circle `sphere c |r|`, by a constant `K` plus a finite sum of simple poles
`m a / ‖w - a‖` with weights `m a ≥ 1`. Then the circle average of `log⁺ ‖F‖` is bounded by
`log⁺ K` plus twice `log⁺` of the *total weight* `∑ a ∈ s, m a`, up to an absolute constant.

The point is the logarithmic dependence on the total weight: bounding `log⁺` of the sum termwise
(`Real.posLog_sum`) would yield a bound linear in `∑ a ∈ s, m a`. Instead, take square roots
first: `‖F w‖ ^ (1/2)` is bounded by `K ^ (1/2) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-1/2)`, whose circle
average is bounded *uniformly* in the poles `a` (`circleAverage_norm_sub_const_rpow_le`), and
Jensen's inequality `Real.circleAverage_posLog_le_posLog_circleAverage'` turns the average of
`log⁺` of this bound into `log⁺` of its average.

The constant `6 * log 2` is `2 * (log 2 + log 2 + log 2)`: one `log 2` from Jensen's inequality,
one from `Real.posLog_add`, and one from the constant `2 = 1 / (p + 1)` in
`circleAverage_norm_sub_const_rpow_le` at `p = -1/2`; the factor `2` undoes the square root. The
term `log⁺ |r|⁻¹` is the radius dependence of that same bound; it vanishes for `1 ≤ |r|`. -/
theorem circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub {E : Type*}
    [NormedAddCommGroup E] {F : ℂ → E} {s : Finset ℂ} {m : ℂ → ℝ} {c : ℂ} {K r : ℝ}
    (hr : r ≠ 0) (hK : 0 ≤ K) (hm : ∀ a ∈ s, 1 ≤ m a)
    (hF : CircleIntegrable (log⁺ ‖F ·‖) c r)
    (h : ∀ᶠ w in codiscreteWithin (sphere c |r|), ‖F w‖ ≤ K + ∑ a ∈ s, m a / ‖w - a‖) :
    circleAverage (log⁺ ‖F ·‖) c r
      ≤ log⁺ K + 2 * log⁺ (∑ a ∈ s, m a) + log⁺ |r|⁻¹ + 6 * log 2 := by
  have hm₀ (a) (ha : a ∈ s) : 0 ≤ m a := zero_le_one.trans (hm a ha)
  -- The explicit bound function for `‖F ·‖ ^ (1/2)`
  set g : ℂ → ℝ := (fun _ ↦ K ^ (2⁻¹ : ℝ)) + ∑ a ∈ s, m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹)) with hg_def
  have hg_apply (w) : g w = K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by
    simp [hg_def]
  have hg₀ (w) : 0 ≤ g w := by
    rw [hg_apply]
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun a ha ↦ mul_nonneg (hm₀ a ha) (by positivity))
  -- Step 1: `‖F w‖ ^ (1/2) ≤ g w` away from a discrete set, by subadditivity of `x ↦ x ^ (1/2)`
  have step1 : ∀ᶠ w in codiscreteWithin (sphere c |r|), ‖F w‖ ^ (2⁻¹ : ℝ) ≤ g w := by
    filter_upwards [h] with w hw
    rw [hg_apply]
    have hterm : ∀ a ∈ s, 0 ≤ m a / ‖w - a‖ := fun a ha ↦ div_nonneg (hm₀ a ha) (by positivity)
    calc ‖F w‖ ^ (2⁻¹ : ℝ)
        ≤ (K + ∑ a ∈ s, m a / ‖w - a‖) ^ (2⁻¹ : ℝ) := by gcongr
      _ ≤ K ^ (2⁻¹ : ℝ) + (∑ a ∈ s, m a / ‖w - a‖) ^ (2⁻¹ : ℝ) :=
          rpow_add_le_add_rpow hK (Finset.sum_nonneg hterm) (by norm_num) (by norm_num)
      _ ≤ K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, (m a / ‖w - a‖) ^ (2⁻¹ : ℝ) := by
          gcongr
          exact rpow_sum_le_sum_rpow s hterm (by norm_num) (by norm_num)
      _ ≤ K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by
          gcongr with a ha
          rw [div_rpow (hm₀ a ha) (norm_nonneg _), rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
          gcongr
          exact rpow_le_self_of_one_le (hm a ha) (by norm_num)
  -- Step 2: `log⁺ ‖F w‖ = 2 * log⁺ (‖F w‖ ^ (1/2)) ≤ 2 * log⁺ (g w)`
  have step2 : ∀ᶠ w in codiscreteWithin (sphere c |r|), log⁺ ‖F w‖ ≤ 2 * log⁺ (g w) := by
    filter_upwards [step1] with w hw
    have h₂ := posLog_le_posLog (neg_one_lt_zero.le.trans (rpow_nonneg (norm_nonneg _) _)) hw
    rw [posLog_rpow (neg_one_lt_zero.le.trans (norm_nonneg _)) (by norm_num)] at h₂
    linarith
  -- Integrability of the bound function and of `log⁺ ∘ g`
  have int_terms : ∀ a ∈ s, CircleIntegrable (m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))) c r :=
    fun a _ ↦ (circleIntegrable_norm_sub_const_rpow (by norm_num)).const_smul
  have int_g : CircleIntegrable g c r := by
    rw [hg_def]
    fun_prop (disch := norm_num)
  -- Step 3: integrate the pointwise bound
  have step3 : circleAverage (log⁺ ‖F ·‖) c r ≤ 2 * circleAverage (log⁺ ∘ g) c r := by
    calc circleAverage (log⁺ ‖F ·‖) c r
        ≤ circleAverage ((2 : ℝ) • log⁺ ∘ g) c r :=
          circleAverage_mono_codiscreteWithin hF (by fun_prop) step2 hr
      _ = 2 * circleAverage (log⁺ ∘ g) c r := by rw [circleAverage_smul, smul_eq_mul]
  -- Step 4: the circle average of `g`, using the uniform bound for the singular terms
  have step4 : circleAverage g c r
      ≤ K ^ (2⁻¹ : ℝ) + 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹) := by
    rw [hg_def, circleAverage_add (circleIntegrable_const _ _ _) (CircleIntegrable.sum _ int_terms),
      circleAverage_const, circleAverage_sum int_terms]
    gcongr
    calc ∑ a ∈ s, circleAverage (m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))) c r
        = ∑ a ∈ s, m a * circleAverage (‖· - a‖ ^ (-(2 : ℝ)⁻¹)) c r := by
          simp only [circleAverage_smul, smul_eq_mul]
      _ ≤ ∑ a ∈ s, m a * (2 * |r| ^ (-(2 : ℝ)⁻¹)) := by
          gcongr with a ha
          · exact hm₀ a ha
          · grw [circleAverage_norm_sub_const_rpow_le hr (by norm_num) (by norm_num)]
            exact le_of_eq (by ring)
      _ = 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹) := by rw [← Finset.sum_mul]; ring
  -- Step 5: Jensen's inequality, and expansion of `log⁺` of the resulting bound
  have hC1 : circleAverage (log⁺ ∘ g) c r ≤ log⁺ (circleAverage g c r) + log 2 :=
    circleAverage_posLog_le_posLog_circleAverage' (fun z _ ↦ hg₀ z) int_g
  have hmono : log⁺ (circleAverage g c r)
      ≤ log⁺ (K ^ (2⁻¹ : ℝ) + 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹)) :=
    posLog_le_posLog (neg_one_lt_zero.le.trans (circleAverage_nonneg_of_nonneg fun z _ ↦ hg₀ z))
      step4
  have e₃ : log⁺ (2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹))
      ≤ log 2 + log⁺ (∑ a ∈ s, m a) + 2⁻¹ * log⁺ |r|⁻¹ := by
    have h₂ : log⁺ (2 * ∑ a ∈ s, m a) ≤ log 2 + log⁺ (∑ a ∈ s, m a) :=
      mod_cast posLog_nat_mul (n := 2)
    calc log⁺ (2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹))
        ≤ log⁺ (2 * ∑ a ∈ s, m a) + log⁺ (|r| ^ (-(2 : ℝ)⁻¹)) := posLog_mul
      _ ≤ log 2 + log⁺ (∑ a ∈ s, m a) + 2⁻¹ * log⁺ |r|⁻¹ := by
          rw [rpow_neg (abs_nonneg r), ← inv_rpow (abs_nonneg r),
            posLog_rpow (neg_one_lt_zero.le.trans (inv_nonneg.2 (abs_nonneg r))) (by norm_num)]
          linarith
  have e₄ : log⁺ (K ^ (2⁻¹ : ℝ) + 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹))
      ≤ log 2 + log⁺ (K ^ (2⁻¹ : ℝ)) + log⁺ (2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹)) :=
    posLog_add
  rw [posLog_rpow (neg_one_lt_zero.le.trans hK) (by norm_num)] at e₄
  linarith
