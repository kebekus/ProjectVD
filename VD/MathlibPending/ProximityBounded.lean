/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Boundedness of the Proximity Function

For an entire function `f : ℂ → ℂ`, the Nevanlinna proximity function `proximity f ⊤` (the circle
average of `log⁺ ‖f ·‖`) is `O(1)` along `atTop` if and only if `f` is constant. This is a
value-distribution-theoretic form of Liouville's theorem,
`ValueDistribution.proximity_isBigO_one_iff_isConst`.

The proof rests on the Poisson–Jensen estimate
`AnalyticOnNhd.log_norm_le_mul_circleAverage_posLog_norm`: if `f` is analytic on `closedBall c R`
and `w` lies in `ball c R`, then `log ‖f w‖` is at most `(R + ‖w - c‖) / (R - ‖w - c‖)` times the
circle average of `log⁺ ‖f ·‖`. Liouville's theorem then gives the claim.

The same estimate gives the log-scale analogue,
`ValueDistribution.proximity_isBigO_log_iff_exists_eq_polynomial`: the proximity function of an
entire function is `O(log)` along `atTop` if and only if the function is a polynomial.

Along the way this file adds the inequality `Real.log_le_posLog` and the bounds `le_poissonKernel`,
`poissonKernel_le` and `poissonKernel_nonneg` for the Poisson kernel on the circle of integration.

The lower bound `1 < ‖canonicalFactor R w z‖` on the open ball, used in the Poisson–Jensen
estimate below, is now in Mathlib, in `Mathlib/Analysis/Complex/CanonicalDecomposition.lean`. So are
the equivalences between bounded range and `IsBigO` asymptotics for functions `ℝ → ℝ` used in the
final argument, in `Mathlib/Analysis/Asymptotics/SpecificAsymptotics.lean`.
-/

public section

open Asymptotics Bornology Complex ComplexConjugate Filter Function MeromorphicOn Metric Real Set
open scoped Topology

variable {f : ℂ → ℂ} {c w z : ℂ} {R : ℝ}

/-!
## The Positive Part of the Logarithm

Mathlib target: `Mathlib/Analysis/SpecialFunctions/Log/PosLog.lean`.
-/

/-- The logarithm is bounded from above by its positive part. -/
theorem Real.log_le_posLog (x : ℝ) : Real.log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

/-!
## Bounds for the Poisson Kernel

Mathlib target: `Mathlib/Analysis/Complex/Poisson.lean`, after `le_re_herglotzRieszKernel`.
-/

/--
Companion theorem to the Poisson Integral Formula: Lower estimate for the Poisson kernel on the
circle of integration.
-/
theorem le_poissonKernel (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    (R - ‖w - c‖) / (R + ‖w - c‖) ≤ poissonKernel c w z := by
  rw [poissonKernel_eq_re_herglotzRieszKernel, comp_apply, herglotzRieszKernel_def]
  exact le_re_herglotzRieszKernel hz hw

/--
Companion theorem to the Poisson Integral Formula: Upper estimate for the Poisson kernel on the
circle of integration.
-/
theorem poissonKernel_le (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    poissonKernel c w z ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel, comp_apply, herglotzRieszKernel_def]
  exact re_herglotzRieszKernel_le hz hw

/-- The Poisson kernel is nonnegative on the circle of integration. -/
theorem poissonKernel_nonneg (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    0 ≤ poissonKernel c w z :=
  (div_nonneg (sub_nonneg.2 (mem_ball_iff_norm.1 hw).le)
    (add_nonneg (pos_of_mem_ball hw).le (norm_nonneg _))).trans (le_poissonKernel hz hw)

/-!
## A Poisson–Jensen Estimate

Mathlib target: `Mathlib/Analysis/Complex/JensenFormula.lean`, after
`MeromorphicOn.log_norm_meromorphicTrailingCoeffAt`.
-/

/--
Poisson–Jensen estimate: if `f` is analytic on `closedBall c R` and `w` lies in `ball c R`, then
`log ‖f w‖` is bounded by `(R + ‖w - c‖) / (R - ‖w - c‖)` times the circle average of `log⁺ ‖f ·‖`.
-/
theorem AnalyticOnNhd.log_norm_le_mul_circleAverage_posLog_norm
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hw : w ∈ ball c R) :
    Real.log ‖f w‖ ≤ (R + ‖w - c‖) / (R - ‖w - c‖) * circleAverage (log⁺ ‖f ·‖) c R := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hwc : ‖w - c‖ < R := mem_ball_iff_norm.1 hw
  have hfw' : AnalyticAt ℂ f w := hf w (ball_subset_closedBall hw)
  -- If `f w = 0`, the left side vanishes and the right side is nonnegative.
  obtain hfw | hfw := eq_or_ne (f w) 0
  · rw [hfw, norm_zero, Real.log_zero]
    exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.2 hwc.le))
      (circleAverage_nonneg_of_nonneg fun _ _ ↦ posLog_nonneg)
  have h₂w : meromorphicOrderAt f w = 0 :=
    hfw'.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hfw
  have h₃f : MeromorphicOn f (sphere c |R|) := by
    rw [abs_of_pos hR]
    exact (hf.mono sphere_subset_closedBall).meromorphicOn
  have h₄w : w ∉ sphere c |R| := by grind [mem_sphere, mem_ball, le_abs_self R]
  have hint : CircleIntegrable (log⁺ ‖f ·‖) c R := circleIntegrable_posLog_norm h₃f
  calc Real.log ‖f w‖
    _ = Real.log ‖meromorphicTrailingCoeffAt f w‖ := by
      rw [hfw'.meromorphicTrailingCoeffAt_of_ne_zero hfw]
    _ ≤ circleAverage (poissonKernel c w • (Real.log ‖f ·‖)) c R := by
      -- Poisson–Jensen formula: the zeros of `f` contribute nonnegative terms.
      rw [MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hw h₂w hf.meromorphicOn]
      refine sub_le_self _ (finsum_nonneg fun i ↦ ?_)
      by_cases hi : i ∈ (divisor f (ball c R)).support
      · refine mul_nonneg (mod_cast (hf.mono ball_subset_closedBall).divisor_nonneg i)
          (log_nonneg (one_lt_norm_canonicalFactor (R := R) (w := i - c) (z := w - c) ?_ ?_ ?_).le)
        · exact mem_ball_zero_iff.2
            (mem_ball_iff_norm.1 ((divisor f (ball c R)).supportWithinDomain hi))
        · exact mem_ball_zero_iff.2 hwc
        · intro h
          obtain rfl : w = i := by simpa using h
          simp [divisor_def, h₂w] at hi
      · simp [notMem_support.1 hi]
    _ ≤ circleAverage (poissonKernel c w • (log⁺ ‖f ·‖)) c R := by
      refine circleAverage_mono ((circleIntegrable_log_norm h₃f).continuousOn_smul
        (continuousOn_poissonKernel_sphere h₄w))
        (hint.continuousOn_smul (continuousOn_poissonKernel_sphere h₄w)) fun x hx ↦ ?_
      rw [abs_of_pos hR] at hx
      simp only [Pi.smul_apply', smul_eq_mul]
      gcongr
      · exact poissonKernel_nonneg hx hw
      · exact Real.log_le_posLog _
    _ ≤ circleAverage (((R + ‖w - c‖) / (R - ‖w - c‖)) • (log⁺ ‖f ·‖)) c R := by
      refine circleAverage_mono (hint.continuousOn_smul (continuousOn_poissonKernel_sphere h₄w))
        (by fun_prop) fun x hx ↦ ?_
      rw [abs_of_pos hR] at hx
      simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
      gcongr
      · exact posLog_nonneg
      · exact poissonKernel_le hx hw
    _ = (R + ‖w - c‖) / (R - ‖w - c‖) * circleAverage (log⁺ ‖f ·‖) c R := circleAverage_smul

/-!
## Boundedness of the Proximity Function

The technical estimate `log_norm_le_three_mul_proximity` is auxiliary to the main results and is
kept `private`.
-/

namespace ValueDistribution

/-- For an entire function `f`, `log ‖f w‖` is bounded by three times the proximity function
evaluated at `2 * ‖w‖`. -/
private theorem log_norm_le_three_mul_proximity (h₁f : AnalyticOnNhd ℂ f univ) :
    Real.log ‖f w‖ ≤ 3 * proximity f ⊤ (2 * ‖w‖) := by
  rw [proximity_top]
  obtain rfl | hw := eq_or_ne w 0
  · simp only [norm_zero, mul_zero, circleAverage_zero]
    linarith [Real.log_le_posLog ‖f 0‖, posLog_nonneg (x := ‖f 0‖)]
  convert (h₁f.mono (subset_univ _)).log_norm_le_mul_circleAverage_posLog_norm (c := 0)
    (R := 2 * ‖w‖) (w := w) (by simp [hw]) using 2
  rw [sub_zero]
  field_simp
  ring

/--
If a function is eventually constant on a codiscrete subset of `ℂ`, then its proximity function is
`O(1)` along `atTop`.
-/
theorem proximity_isBigO_one_of_eventuallyConst {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (h : EventuallyConst f (codiscrete ℂ)) :
    proximity f ⊤ =O[atTop] (1 : ℝ → ℝ) := by
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.1 h
  refine .of_bound (log⁺ ‖c‖) ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  simp [proximity_congr_codiscrete hc hr, abs_of_nonneg posLog_nonneg]

/--
An entire function `ℂ → ℂ` has bounded proximity function if and only if it is constant. This is a
value-distribution-theoretic form of Liouville's theorem.
-/
theorem proximity_isBigO_one_iff_isConst (h₁f : AnalyticOnNhd ℂ f univ) :
    proximity f ⊤ =O[atTop] (1 : ℝ → ℝ) ↔ f.IsConst := by
  have hcont : Continuous f := h₁f.continuous
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Continuous.isBounded_range_iff_isBigO_atTop_of_even (by fun_prop) proximity_even,
      isBounded_iff_forall_norm_le] at h
    obtain ⟨C, hC⟩ := h
    refine (analyticOnNhd_univ_iff_differentiable.1 h₁f).isConst_of_isBounded
      (isBounded_iff_forall_norm_le.2 ⟨exp (3 * C), ?_⟩)
    rintro _ ⟨y, rfl⟩
    obtain hy | hy := eq_or_ne (f y) 0
    · rw [hy, norm_zero]
      positivity
    rw [← Real.log_le_log_iff (norm_pos_iff.2 hy) (Real.exp_pos _), Real.log_exp]
    calc Real.log ‖f y‖
      _ ≤ 3 * proximity f ⊤ (2 * ‖y‖) := log_norm_le_three_mul_proximity h₁f
      _ ≤ 3 * C := by
        gcongr
        exact (Real.le_norm_self _).trans (hC _ ⟨2 * ‖y‖, rfl⟩)
  · obtain ⟨c, rfl⟩ := h.exists_eq_const
    exact proximity_isBigO_one_of_eventuallyConst (.const c)

/-!
## Polynomial Growth of the Proximity Function

The log-scale analogue of `proximity_isBigO_one_iff_isConst`: an entire function has
proximity function `O(log)` if and only if it is a polynomial.
-/

/-- The proximity function of a polynomial is `O(log)`. -/
lemma proximity_polynomial_isBigO_log (p : Polynomial ℂ) :
    proximity p.eval ⊤ =O[atTop] Real.log := by
  obtain ⟨C, hC⟩ := p.isBigO_cobounded_pow_natDegree.bound
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hC
  have hcont : Continuous fun z : ℂ ↦ log⁺ ‖p.eval z‖ := by fun_prop
  set g : ℝ → ℝ := fun r ↦ log⁺ C + p.natDegree * Real.log r
  have hg_isBigO : g =O[atTop] Real.log :=
    isLittleO_const_log_atTop.isBigO.add (isBigO_const_mul_self _ _ _)
  refine IsBigO.trans (.of_bound 1 ?_) hg_isBigO
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop R] with r hr hRr
  have habs : |r| = r := abs_of_nonneg (by linarith)
  have hgr : 0 ≤ g r :=
    add_nonneg posLog_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr))
  rw [one_mul, Real.norm_of_nonneg (proximity_nonneg _), Real.norm_of_nonneg hgr, proximity_top]
  refine circleAverage_mono_on_of_le_circle hcont.continuousOn.circleIntegrable' fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm, habs] at hx
  calc log⁺ ‖p.eval x‖
    _ ≤ log⁺ (C * r ^ p.natDegree) := by
      refine posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) ?_
      have hxR : x ∈ (closedBall (0 : ℂ) R)ᶜ := by simpa [hx] using hRr
      simpa only [norm_pow, hx] using hR hxR
    _ ≤ log⁺ C + log⁺ (r ^ p.natDegree) := posLog_mul
    _ = log⁺ C + p.natDegree * log⁺ r := by rw [posLog_pow]
    _ = g r := by rw [posLog_eq_log (x := r) (by rwa [habs])]

/-- The log-scale Liouville theorem: an entire function `ℂ → ℂ` has proximity function `O(log)` if
and only if it is a polynomial. -/
theorem proximity_isBigO_log_iff_exists_eq_polynomial (h₁f : AnalyticOnNhd ℂ f univ) :
    proximity f ⊤ =O[atTop] Real.log ↔ ∃ p : Polynomial ℂ, f = p.eval := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h.bound
    refine ((analyticOnNhd_univ_iff_differentiable.1 h₁f).exists_eq_polynomial_eval_of_isBigO_pow
      (n := ⌈3 * C⌉₊) (.of_bound (Real.exp (3 * C * Real.log 2)) ?_)).imp fun p hp ↦ hp.2
    simp only [norm_pow]
    have htend : Tendsto (fun w : ℂ ↦ 2 * ‖w‖) (cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop.const_mul_atTop two_pos
    filter_upwards [htend.eventually hC, eventually_cobounded_le_norm (E := ℂ) 1,
      htend.eventually (eventually_ge_atTop 1)] with w hCw hw1 hw2
    obtain hfw | hfw := eq_or_ne (f w) 0
    · rw [hfw, norm_zero]
      positivity
    have hwpos : 0 < ‖w‖ := by linarith
    rw [Real.norm_of_nonneg (proximity_nonneg _), Real.norm_of_nonneg (Real.log_nonneg hw2),
      Real.log_mul two_ne_zero hwpos.ne'] at hCw
    have hlog : Real.log ‖f w‖ ≤ 3 * C * Real.log 2 + ⌈3 * C⌉₊ * Real.log ‖w‖ :=
      calc Real.log ‖f w‖
        _ ≤ 3 * proximity f ⊤ (2 * ‖w‖) := log_norm_le_three_mul_proximity h₁f
        _ ≤ 3 * (C * (Real.log 2 + Real.log ‖w‖)) := by gcongr
        _ = 3 * C * Real.log 2 + 3 * C * Real.log ‖w‖ := by ring
        _ ≤ 3 * C * Real.log 2 + ⌈3 * C⌉₊ * Real.log ‖w‖ := by
          gcongr
          · exact Real.log_nonneg hw1
          · exact Nat.le_ceil _
    calc ‖f w‖
      _ = Real.exp (Real.log ‖f w‖) := (Real.exp_log (norm_pos_iff.2 hfw)).symm
      _ ≤ Real.exp (3 * C * Real.log 2 + ⌈3 * C⌉₊ * Real.log ‖w‖) := Real.exp_le_exp.2 hlog
      _ = Real.exp (3 * C * Real.log 2) * ‖w‖ ^ ⌈3 * C⌉₊ := by
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  · rintro ⟨p, rfl⟩
    exact proximity_polynomial_isBigO_log p

end ValueDistribution
