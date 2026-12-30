# Plan: The Lemma on the Logarithmic Derivative

Working plan for formalizing Nevanlinna's *Lemma on the Logarithmic Derivative* (LLD),
in a form that fits the existing Value Distribution library in
`Mathlib/Analysis/Complex/ValueDistribution/` and can be upstreamed as a sequence of
PR-sized pieces. Prepared 2026-07-07 against the Mathlib checkout in `.lake`
(commit of 2026-07-07).

---

## 1. Goal

**Classical statement.** For `f` meromorphic on `ℂ`,

```
m(r, f′/f) = O( log⁺ T(r, f) + log r )   as r → ∞, outside a set of finite Lebesgue measure.
```

This is the key analytic input for the Second Main Theorem. References:

- Lang, *Introduction to Complex Hyperbolic Spaces* [MR886677], Ch. VI
  (pin the exact section number from the book when writing doc-strings);
- Lang–Cherry, *Topics in Nevanlinna Theory*, Springer LNM 1433, Ch. I
  (sharp error terms; a good model for the two-radius estimate);
- Hayman, *Meromorphic Functions*, §3.1 (classical proof);
- Cherry–Ye, *Nevanlinna's Theory of Value Distribution*, Ch. 3
  (Gol'dberg–Grinshtein-type sharp constants — an optional refinement, not the target).

**Formal target.** Three theorems, in decreasing order of "quantitativeness":

```lean
-- (T1) Two-radius estimate: fully exceptional-set-free, the analytic core.
theorem ValueDistribution.exists_proximity_logDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ c, 0 ≤ c ∧ ∀ r R, 1 ≤ r → r < R →
      proximity (logDeriv f) ⊤ r
        ≤ c * (log⁺ (characteristic f ⊤ R) + log R + log⁺ (R - r)⁻¹ + 1)

-- (T2) Borel growth lemma: pure real analysis, no complex analysis at all.
theorem MonotoneOn.eventually_le_two_mul {S : ℝ → ℝ} {a : ℝ}
    (h₁ : MonotoneOn S (Set.Ici a)) (h₂ : ∀ r ∈ Set.Ici a, 1 ≤ S r) :
    ∀ᶠ r in volume.cofinite ⊓ atTop, S (r + (S r)⁻¹) ≤ 2 * S r

-- (T3) The Lemma on the Logarithmic Derivative.
theorem ValueDistribution.isBigO_proximity_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f) :
    proximity (logDeriv f) ⊤ =O[volume.cofinite ⊓ atTop]
      fun r ↦ log⁺ (characteristic f ⊤ r) + log r
```

Plus a corollary with **no exceptional set** for functions of finite order
(cheap from T1 with `R := 2 * r`, no Borel lemma needed — a good intermediate milestone):

```lean
theorem ValueDistribution.isBigO_proximity_logDeriv_of_isBigO_rpow {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Meromorphic f) (h : characteristic f ⊤ =O[atTop] (· ^ ρ)) :
    proximity (logDeriv f) ⊤ =O[atTop] Real.log
```

### Design decisions (and why)

1. **`m(r, f′/f)` is `proximity (logDeriv f) ⊤ r`.** Mathlib's `logDeriv f = deriv f / f`
   (`Mathlib/Analysis/Calculus/LogDeriv.lean`) is exactly `f′/f`, and
   `Meromorphic.logDeriv : Meromorphic f → Meromorphic (logDeriv f)` already exists.
   `logDeriv f` takes junk values where `f` is not differentiable, but `proximity` only
   sees the codiscrete equivalence class, so this is harmless.

2. **Exceptional set = the filter `volume.cofinite ⊓ atTop`.**
   `MeasureTheory.Measure.cofinite` exists (`mem_cofinite : s ∈ μ.cofinite ↔ μ sᶜ < ∞`,
   `eventually_cofinite`), so "for all large `r` outside a set of finite measure" is
   literally `∀ᶠ r in volume.cofinite ⊓ atTop`. No new filter needed. This gives clean
   `IsBigO` statements in the style of `isBigO_characteristic_sub_characteristic_inv`.

3. **No nondegeneracy hypothesis in the final statements.** If `f ≡ 0` away from a
   discrete set (`meromorphicOrderAt f = ⊤` everywhere), then `logDeriv f = 0` on a
   codiscrete open set, `proximity (logDeriv f) ⊤ r = 0` for `r ≠ 0`, and all statements
   hold trivially. Handle this case first in the proofs
   (`Meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall`, already in
   `Mathlib/Analysis/Meromorphic/RCLike.lean`, does the case split).

4. **Right-hand side uses `log⁺ (characteristic …)`,** not `log (characteristic …)`:
   `characteristic` is only eventually nonnegative and can be bounded (rational `f`),
   so `log⁺` avoids sign traps inside `IsBigO`. The `+ log r` term dominates in the
   rational case, so T3 is meaningful for every meromorphic `f`.

5. **Constants.** T1 carries a single existential constant `c` (depending on `f` through
   `log ‖f 0‖`, `log ‖meromorphicTrailingCoeffAt f 0‖`, i.e. the same normalization data
   already appearing in the First Main Theorem). An absolute-constant version à la
   Gol'dberg–Grinshtein is *not* the target; it can be refined later if ever needed.

6. **Proof route** = classical Nevanlinna/Lang route:
   differentiated Poisson–Jensen formula → pointwise bound on `|f′/f|` on the circle
   `|z| = r` in terms of data at radius `ρ = (r+R)/2` → integrate `log⁺` using concavity
   of `log` and the exponent-`1/2` trick for the sum over zeros/poles → Borel growth
   lemma to eliminate the second radius. Every analytic ingredient is either already in
   Mathlib or isolated below as a named work item.

---

## 2. Inventory

### Already available (verified in the 2026-07-07 checkout)

| Ingredient | Name(s) |
|---|---|
| VD functions & FMT | `ValueDistribution.proximity/logCounting/characteristic`, `characteristic_sub_characteristic_inv_le`, `abs_characteristic_sub_characteristic_shift_le` |
| Monotonicity of `T` | `ValueDistribution.characteristic_monotoneOn` (Cartan.lean) |
| `logDeriv` calculus | `logDeriv_apply/_mul/_div/_prod/_fun_zpow/_comp`, `Meromorphic.logDeriv`, `MeromorphicOn.logDeriv` |
| Meromorphic derivatives | `MeromorphicAt.deriv`, `meromorphicOrderAt_deriv_eq_sub_one`, `meromorphicOrderAt_div/_inv/_mul` |
| Canonical factors | `Complex.canonicalFactor` + full API (`norm_canonicalFactor_eval_circle_eq_one`, `divisor_canonicalFactor`, …), `CanonicalDecomp`, `MeromorphicOn.exists_canonicalDecomp` |
| Extended decomposition | `ECanonicalDecomp`, `exists_ecanonicalDecomp` (in Mathlib, `Mathlib/Analysis/Complex/CanonicalDecomposition.lean`) |
| Poisson–Jensen | `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt` (Mathlib, `Mathlib/Analysis/Complex/JensenFormula.lean`) |
| Herglotz–Riesz kernel | `herglotzRieszKernel` + bounds `re_herglotzRieszKernel_le`, `le_re_herglotzRieszKernel`; Poisson representation for `DiffContOnCl` and `HarmonicOnNhd` |
| Cauchy integrals of L¹ data | `Complex.hasFPowerSeriesOn_cauchy_integral` (analyticity in the pole for merely `CircleIntegrable f`) |
| Differentiation under ∫ | `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (`ParametricIntegral.lean`, `𝕜 = ℂ` via `RCLike`) |
| Analytic-completion tools | `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`, `AnalyticOnNhd.eq_const_of_re_eq_const`, `DifferentiableOn.isExactOn_ball` (primitives on balls), `AnalyticAt.harmonicAt_log_norm` |
| `log⁺` toolkit | `posLog_mul/_add/_sum/_prod/_pow`, `posLog_sub_posLog_inv`, `half_mul_log_add_log_abs`, `posLog_norm_sum_le` |
| Exact circle averages | `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, `…_of_mem_closedBall`, Jensen `MeromorphicOn.circleAverage_log_norm` |
| Integrability | `MeromorphicOn.circleIntegrable_log_norm/_posLog_norm`, `intervalIntegrable_rpow'` (exponent > −1) |
| Jensen inequality (integral) | `ConcaveOn.le_map_average` / `le_map_integral` + `strictConcaveOn_log_Ioi`; `circleAverage_eq_intervalAverage` |
| Exceptional-set filter | `MeasureTheory.Measure.cofinite` |
| Covering lemma | `Vitali.exists_disjoint_subfamily_covering_enlargement(_closedBall)` |
| Jordan inequality | `Real.mul_le_sin : 2/π * x ≤ sin x` on `[0, π/2]` |

### Missing (= the actual work, grouped into work packages A–E below)

- ~~meromorphic order/congruence/arithmetic API for `logDeriv` (A)~~ ✅ done;
- ~~`posLog_rpow`, `abs_log_eq_posLog_add_posLog_inv` (A)~~ ✅ done;
- ~~derivative of the Cauchy integral in the pole variable (B1)~~ ✅ done (with B2–B3);
- ~~differentiated Poisson(–Schwarz) representation for ball-nonvanishing functions (B4)~~ ✅ done;
- ~~`logDeriv` of `canonicalFactor` + bounds (B5)~~ ✅ done, in Mathlib (PR #43985);
- ~~differentiated Poisson–Jensen formula (B6)~~ ✅ done;
- ~~uniform circle-average bound for `‖· − a‖^(−1/2)` (C2)~~ ✅ done;
- ~~concavity estimate `circleAverage log⁺ u ≤ log⁺ (circleAverage u) + log 2` (C1)~~ ✅ done;
- ~~unintegrated counting function vs. `logCounting` (C3)~~ ✅ done;
- ~~the two-radius estimate T1 (C4)~~ ✅ done;
- ~~the Borel growth lemma T2 (D)~~ ✅ done;
- ~~final assembly T3 + corollaries (E)~~ ✅ done.

**All work packages are complete (2026-07-08); the Lemma on the Logarithmic Derivative is
fully formalized.** Remaining: upstreaming (see §8) and the post-LLD items (§10).

---

## 3. Work package A — meromorphic API for `logDeriv`

**✅ DONE (2026-07-07), now merged into Mathlib** as
`Mathlib/Analysis/Meromorphic/LogDeriv.lean` and
`Mathlib/Analysis/SpecialFunctions/Log/PosLog.lean`; the local files have been deleted. Deviations from the sketch below: statements are in
Mathlib-ready generality (`𝕜 → 𝕜'` where possible; order lemmas over `𝕜 → 𝕜` with
`[CompleteSpace 𝕜] [CharZero 𝕜]`); added the helper `MeromorphicOn.ne_zero_mem_codiscreteWithin`
and, beyond `logDeriv_mul_eventuallyEq`, the `Finset`/`finprod`/`zpow` versions including the
B6-shaped `logDeriv_finprod_zpow_eventuallyEq` (divisor-style `ℤ`-exponents).

*Now in Mathlib as `Mathlib/Analysis/Meromorphic/LogDeriv.lean`. Independent of everything
else.*

```lean
-- pointwise meromorphy (one-liner: h.deriv.div h)
theorem MeromorphicAt.logDeriv {f : ℂ → ℂ} (h : MeromorphicAt f x) :
    MeromorphicAt (logDeriv f) x

-- the crucial structural fact: logDeriv has at worst SIMPLE poles.
-- At zeros/poles of f (order n ∉ {0, ⊤}): order (logDeriv f) = −1
theorem meromorphicOrderAt_logDeriv_eq_neg_one {f : ℂ → ℂ}
    (hf : MeromorphicAt f x) (h₁ : meromorphicOrderAt f x ≠ 0)
    (h₂ : meromorphicOrderAt f x ≠ ⊤) :
    meromorphicOrderAt (logDeriv f) x = -1
  -- proof: meromorphicOrderAt_div + meromorphicOrderAt_deriv_eq_sub_one
  --        (char-0 hypothesis is automatic over ℂ)

-- at order-0 points, logDeriv is analytic-in-the-NF-sense:
theorem meromorphicOrderAt_logDeriv_nonneg {f : ℂ → ℂ}
    (hf : MeromorphicAt f x) (h : meromorphicOrderAt f x = 0) :
    0 ≤ meromorphicOrderAt (logDeriv f) x

-- congruence: logDeriv only depends on the codiscrete class (equality on an open
-- codiscrete set gives equality of derivatives there)
theorem logDeriv_congr_codiscreteWithin {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : f =ᶠ[codiscreteWithin U] g) :
    logDeriv f =ᶠ[codiscreteWithin U] logDeriv g

-- arithmetic, codiscrete versions (the pointwise logDeriv_mul needs nonvanishing;
-- for meromorphic f, g of order ≠ ⊤ the bad set is discrete):
theorem logDeriv_mul_eventuallyEq {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h'f : ∀ x, meromorphicOrderAt f x ≠ ⊤) (h'g : ∀ x, meromorphicOrderAt g x ≠ ⊤) :
    logDeriv (f * g) =ᶠ[codiscrete ℂ] logDeriv f + logDeriv g
-- + finprod and zpow versions, localized (codiscreteWithin U) as needed for B6
```

Also fold in the two tiny `posLog` gaps (target `Mathlib/Analysis/SpecialFunctions/Log/PosLog.lean`):

```lean
theorem Real.posLog_rpow (hx : 0 ≤ x) (hα : 0 ≤ α) : log⁺ (x ^ α) = α * log⁺ x
theorem Real.abs_log_eq_posLog_add_posLog_inv : |log x| = log⁺ x + log⁺ x⁻¹
  -- from half_mul_log_add_log_abs and posLog_sub_posLog_inv
```

Notes:
- *Not needed for the LLD:* `divisor (logDeriv f)` computations and
  `N(r, f′/f)`-type bounds. They will matter for the Second Main Theorem
  (through `N̄`), but keep them out of scope here to keep the PR small.
- Estimated size: ~250 lines. Difficulty: low.

---

## 4. Work package B — the differentiated Poisson–Jensen formula

*The complex-analytic heart. Target statement (centered at 0, which is all that
value distribution needs; general center can be added later by translation):*

```lean
/-- **Differentiated Poisson–Jensen formula**: away from a discrete set, the
logarithmic derivative of a meromorphic function on `closedBall 0 R` is the circle
average of `log ‖f ·‖` against the `w`-derivative of the Herglotz–Riesz kernel,
corrected by the logarithmic derivatives of the canonical factors. -/
theorem MeromorphicOn.logDeriv_eventuallyEq_circleAverage_sub_finsum {f : ℂ → ℂ} {R : ℝ}
    (h₁f : MeromorphicOn f (closedBall 0 R))
    (h₂f : ∀ u ∈ closedBall (0 : ℂ) R, meromorphicOrderAt f u ≠ ⊤) :
    logDeriv f =ᶠ[codiscreteWithin (ball 0 R)]
      fun w ↦ circleAverage (fun ζ ↦ derivHerglotzRieszKernel w ζ • Real.log ‖f ζ‖) 0 R
        - ∑ᶠ a, (divisor f (ball 0 R) a) • logDeriv (canonicalFactor R a) w
```

Sign check (`f = id`, `R = 1`): `divisor = δ₀`, `canonicalFactor 1 0 = (·)⁻¹`,
`logDeriv (·⁻¹) w = −1/w`, kernel term `= 0`; RHS `= 0 − (−1/w) = 1/w = logDeriv id w`. ✓
(The sign is `−Σ` because `ECanonicalDecomp` uses `canonicalFactor ^ (−divisor)`.)

The classical shape is recovered via B5:
`logDeriv (canonicalFactor R w) z = −((z − w)⁻¹ + conj w / (R² − conj w * z))`.

**✅ B1–B3 DONE (2026-07-07), now in Mathlib** as part of
`Mathlib/MeasureTheory/Integral/CircleIntegral.lean`; compiled
lint-clean, ~230 lines. Deviations from the sketch below: B2/B3 are stated for the integrand
`fun ζ ↦ herglotzRieszKernel 0 w ζ • g ζ` with `g` valued in a complex Banach space (B4 will
instantiate `g := fun ζ ↦ (log ‖h ζ‖ : ℂ)`); B3 carries the extra hypothesis `w ∈ ball 0 R`
(needed for integrability — without it the statement is false when only the real part of the
integrand is integrable); B2's derivative is proved directly by the dominated-derivative theorem
(not via B1 and partial fractions), and the analyticity record comes as corollaries
`differentiableOn_/analyticOnNhd_circleAverage_herglotzRieszKernel_smul` via
`DifferentiableOn.analyticOnNhd` rather than `hasFPowerSeriesOn_cauchy_integral`. The kernel's
continuity on the sphere is proved inline (private lemma) to keep the file independent of the
pending Poisson–Jensen chain.

### B1. Derivative of the Cauchy integral (new, Mathlib-worthy on its own)

```lean
theorem hasDerivAt_circleIntegral_sub_inv_smul {g : ℂ → E}
    (hg : CircleIntegrable g c R) (hw : w ∈ ball c R) :
    HasDerivAt (fun w ↦ ∮ z in C(c, R), (z - w)⁻¹ • g z)
      (∮ z in C(c, R), ((z - w) ^ 2)⁻¹ • g z) w
```

Proof: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` over `𝕜 = ℂ`
(parametrize by `θ ∈ [0, 2π]`; the integrand is smooth in `w` with derivative
dominated by `C_K · ‖g (circleMap c R θ)‖` on a closed sub-ball, which is
interval-integrable). Complements `hasFPowerSeriesOn_cauchy_integral`, which
already gives analyticity but not this closed form at off-center points.

### B2–B3. The kernel integral and its derivative/real part

For real `g` with `CircleIntegrable g 0 R`, set `F g w := circleAverage (herglotzRieszKernel 0 w • g) 0 R`.
Using `herglotzRieszKernel 0 w ζ = 2 * ζ * (ζ - w)⁻¹ - 1` and
`circleAverage_eq_circleIntegral`, `F g` is (up to a constant) a Cauchy integral of
`ζ ↦ 2ζ • g ζ`. Record:

```lean
-- analyticity on the ball  (from hasFPowerSeriesOn_cauchy_integral)
-- derivative:
theorem hasDerivAt_circleAverage_herglotzRieszKernel_smul
    (hg : CircleIntegrable g 0 R) (hw : w ∈ ball 0 R) :
    HasDerivAt (fun w ↦ circleAverage (herglotzRieszKernel 0 w • g) 0 R)
      (circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • g ζ) 0 R) w
-- real part (Re commutes with the integral):
theorem re_circleAverage_herglotzRieszKernel_smul (hg : CircleIntegrable g 0 R) :
    (circleAverage (herglotzRieszKernel 0 w • g) 0 R).re
      = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • g) 0 R
```

**✅ B4–B5 DONE (2026-07-07).** Implemented in `VD/LLD/PoissonSchwarzDeriv.lean` (~230 lines);
compiles lint-clean. Deviations from the sketches below: B4 is named
`MeromorphicOn.logDeriv_eq_circleAverage` (dot notation on the closed-ball meromorphy); its proof
follows steps 1–4 exactly, with step 1's analyticity from the B2 corollary
`analyticOnNhd_circleAverage_herglotzRieszKernel_smul` and step 3's constant obtained via
`IsOpen.exists_is_const_of_deriv_eq_zero` applied to `h · exp (−G)`. The boundary special case is
`circleAverage_smul_log_norm_sub_sphere`. B5's `Complex.logDeriv_canonicalFactor` carries the
additional (necessary) hypothesis `R ≠ 0`; the norm bound
`Complex.norm_logDeriv_canonicalFactor_le` needs no `w ≠ a` hypothesis — at `w = a` both sides
degenerate gracefully (`0 ≤ …` by the junk-value conventions).

**B4 reworked for submission (2026-11-25).** `VD/LLD/PoissonSchwarzDeriv.lean` is now PR-ready
(~90 lines of Lean code) and carries its own upstreaming plan. Changes against the sketch below:

- *Generality.* `MeromorphicOn.logDeriv_eq_circleAverage` holds for an arbitrary centre `c`, like
  the Poisson–Jensen formula; it is derived by translation from a private centred lemma. The
  kernel is `derivHerglotzRieszKernel c w z = 2 * (z - c) / (z - w) ^ 2`, with the centre as first
  argument like `herglotzRieszKernel` and `poissonKernel`, and comes with
  `hasDerivAt_herglotzRieszKernel`. The boundary special case is renamed to
  `circleAverage_derivHerglotzRieszKernel_smul_log`, mirroring `circleAverage_poissonKernel_smul_log`.
- *Proof.* Steps 3–4 are replaced by a shorter argument that needs no primitive of `logDeriv h`:
  by step 2, `exp ∘ F` and `h` have the same norm near `w`, and holomorphic functions with the
  same norm have the same logarithmic derivative (maximum modulus principle applied to the
  quotient; new lemma `AnalyticAt.logDeriv_eq_of_eventually_norm_eq`). The imports of
  `HasPrimitives` and `OpenMapping` are gone.
- *Split-offs.* Step 2 is the public theorem
  `MeromorphicOn.circleAverage_poissonKernel_smul_log_norm_of_ne_zero` (Poisson integral formula
  for `log ‖h ·‖`, any centre); `CircleIntegrable.ofReal` is new.

### B4. Differentiated Poisson representation for ball-nonvanishing functions

```lean
/-- If `h` is meromorphic on the closed ball, analytic and nonvanishing on the open
ball, its logarithmic derivative is the circle average of `log ‖h ·‖` against the
derived kernel. -/
theorem logDeriv_eq_circleAverage {h : ℂ → ℂ} (h₁ : MeromorphicOn h (closedBall 0 R))
    (h₂ : AnalyticOnNhd ℂ h (ball 0 R)) (h₃ : ∀ z ∈ ball 0 R, h z ≠ 0)
    (hw : w ∈ ball 0 R) :
    logDeriv h w = circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • Real.log ‖h ζ‖) 0 R
```

Proof sketch (all tools exist):
1. `F := F (log ‖h ·‖)` is analytic on the ball with the derivative from B2–B3;
   integrability from `MeromorphicOn.circleIntegrable_log_norm`.
2. `Re (F w) = log ‖h w‖` for `w ∈ ball`: apply the (pending) Poisson–Jensen theorem
   `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt` to `h` — the divisor term
   vanishes since `h` has no zeros/poles in the ball, and
   `meromorphicTrailingCoeffAt h w = h w` at analytic nonvanishing points.
3. `logDeriv h` is analytic on the ball and has a primitive `G` there
   (`DifferentiableOn.isExactOn_ball`); then `(h · exp (−G))′ = 0`, so `h = κ · exp G`
   on the connected ball with `κ ≠ 0`, hence `Re G = log ‖h ·‖ − log |κ|`.
4. `F − G` is analytic with constant real part `log |κ|`, hence constant
   (`AnalyticOnNhd.eq_const_of_re_eq_const`); differentiate: `F′ = G′ = logDeriv h`. ∎

Crucially, `h₃` is required only on the **open** ball, so B4 applies both to the
`ECanonicalDecomp` remainder `h` *and* to `h = (· − u)` with `u` on the **sphere** —
which yields the boundary-divisor correction for free:

```lean
-- special case, u ∈ sphere 0 R, w ∈ ball 0 R:
--   circleAverage (fun ζ ↦ (2ζ/(ζ−w)²) • log ‖ζ − u‖) 0 R = (w − u)⁻¹
```

### B5. `logDeriv` of the canonical factor

**✅ In Mathlib (PR #43985, merged 2026-12-30)**, in `Analysis/Complex/CanonicalDecomposition.lean`.
The merged hypotheses differ from the sketch below: `Complex.logDeriv_canonicalFactor` takes only
`canonicalFactor R w z ≠ 0`; `Complex.norm_logDeriv_canonicalFactor_le` takes `w ∈ ball 0 R` and
`z ∈ ball 0 R`, and its bound reads `‖z - w‖⁻¹ + (R - ‖z‖)⁻¹`.

```lean
theorem Complex.logDeriv_canonicalFactor {R : ℝ} {w z : ℂ} (hR : R ≠ 0) (h₁z : z ≠ w)
    (h₂z : (R:ℂ)^2 - conj w * z ≠ 0) :
    logDeriv (canonicalFactor R w) z = -((z - w)⁻¹ + conj w / (R ^ 2 - conj w * z))

-- the bound used in C4: for ‖w‖ < R and ‖z‖ = r < R,
theorem Complex.norm_logDeriv_canonicalFactor_le … :
    ‖logDeriv (canonicalFactor R w) z‖ ≤ ‖z - w‖⁻¹ + (R - r)⁻¹
  -- since ‖R² − conj w * z‖ ≥ R² − ‖w‖·r > R(R − r)
```

### B6. Assembly of the differentiated Poisson–Jensen formula

**✅ DONE (2026-07-08).** Implemented in `VD/LLD/PoissonJensenDeriv.lean` (~330 lines); compiles
lint-clean. Deviations from the sketch below: the statement writes the integrand with an explicit
complex cast, `(2 * ζ / (ζ - w) ^ 2) • (Real.log ‖f ζ‖ : ℂ)`, matching B4; no positivity
hypothesis on `R` (for `R ≤ 0` the ball is empty and the statement is vacuous). The proof follows
steps 1–3 exactly, with the package-A lemma `logDeriv_finprod_zpow_eventuallyEq` expanding both
finprods; order-≠-⊤ bookkeeping for the product factors runs through `meromorphicOrderAt_prod`,
`meromorphicOrderAt_zpow` and `WithTop.sum_ne_top/mul_ne_top`. Private helpers: continuity and
integrability of the derived kernel `2ζ/(ζ−w)²` on the sphere, `meromorphicOrderAt (· - v) ≠ ⊤`,
and `logDeriv (· - v) w = (w - v)⁻¹`. The sphere-divisor cancellation works as predicted via
`circleAverage_smul_log_norm_sub_sphere`.

Renamed 2026-09-20 (the statement is an `=ᶠ`, not a `Set.EqOn`), and the hypothesis `h₂f` now
quantifies over `u ∈ closedBall 0 R` rather than over the subtype. The derived kernel `2ζ/(ζ−w)²` is
now the def `derivHerglotzRieszKernel` (in `PoissonSchwarzDeriv.lean`, with `_def`/`_fun_def`
lemmas mirroring `herglotzRieszKernel_def`), used in the statements of B4, B5's boundary case, B6
and the pointwise estimate. Since 2026-11-25 the kernel takes the centre as its first argument, so
B6 and the pointwise estimate read `derivHerglotzRieszKernel 0 w ζ`, and the sphere-divisor
cancellation uses `circleAverage_derivHerglotzRieszKernel_smul_log`.

Mirror the proof of `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt₀` in Mathlib's
`Mathlib/Analysis/Complex/JensenFormula.lean`:

1. Take the extended decomposition
   `f =ᶠ[codiscreteWithin closedBall] (∏ᶠ cF^(−D_ball)) * (∏ᶠ (· − u)^(D_sphere)) • h`
   (`exists_ecanonicalDecomp`; the degenerate `order = ⊤` case is excluded by `h₂f`).
2. Apply the codiscrete `logDeriv` arithmetic from package A:
   `logDeriv f =ᶠ[codiscreteWithin ball] −Σᶠ D_ball • logDeriv cF + Σᶠ D_sphere • logDeriv (· − u) + logDeriv h`.
3. Rewrite `logDeriv h` by B4; on the sphere,
   `log ‖h‖ =ᵃᵉ log ‖f‖ − Σ D_ball · log ‖cF‖ − Σ D_sphere · log ‖· − u‖`,
   where the `cF` terms vanish (`norm_canonicalFactor_eval_circle_eq_one`) and each
   sphere term integrates to `(w − u)⁻¹` by the B4 special case — cancelling the
   `Σ D_sphere` terms from step 2 exactly. (Same cancellation pattern as in the
   existing Poisson–Jensen proof, with `logDeriv` in place of `log ‖·‖`.)

Estimated size: B1–B3 ≈ 250 lines; B4–B5 ≈ 250 lines; B6 ≈ 300–400 lines
(finsum/divisor bookkeeping dominates; the pattern is established in the Poisson–Jensen proof).
Difficulty: B6 medium-high (bookkeeping), everything else low-medium.

---

## 5. Work package C — circle-average estimates and the two-radius bound (T1)

**✅ C1–C3 DONE (2026-07-07).** C1 is merged into Mathlib (`Analysis/Complex/ValueDistribution/LogDerivLemma.lean`), C2 is
merged into Mathlib (`Analysis/SpecialFunctions/Integrals/CircleAverageRpow.lean`, 2026-12), C3 has
been upstreamed. The chord lemmas underlying C2 were submitted on 2026-09-20 as PR #43958 and have
been merged into Mathlib (2026-11). Deviations from the sketches below:

- **C2** needs no case split at all. The law of cosines
  `‖circleMap 0 r θ − a‖² = (r−‖a‖)² + 4r‖a‖·sin²((θ − arg a)/2)` gives the sharp universal bound
  `‖circleMap 0 r θ − a‖ ≥ r·|sin ((θ − arg a)/2)|` (from
  `(r−s)² + 4rs·t = (1−t)(r−s)² + t(r+s)²`), valid for **every** `a : ℂ`. The chord lemmas
  (`norm_circleMap_sub_circleMap_sq`, `mul_abs_sin_le_norm_circleMap_zero_sub`) are now in
  `Mathlib/.../Complex/CircleMap.lean` (merged as PR #43958). A single Jordan-inequality majorant
  `(r/π·min(θ, 2π−θ))^p` covers all base points; its integral is exactly `2π/(p+1)·r^p`, so the
  statement is proved for general `-1 < p ≤ 0` with constant `1/(p+1)` (`= 2` at `p = −1/2`,
  equality at `p = 0`). Until 2026-11-24 the majorant was the sum
  `(r/(2π)·θ)^p + (r/(2π)·(2π−θ))^p`, which gave the constant `2/(p+1)`; the sharper bound lowers
  the constant of the exponent-`1/2` trick in `LogDerivEstimates.lean` from `8·log 2` to
  `6·log 2`. Negative and zero radii are handled by Mathlib's
  `circleIntegrable_neg_radius` / `circleIntegrable_zero_radius` / `circleAverage_abs_radius`.
  The rotation by `arg (a − c)` uses `circleAverage_eq_integral_add` and its integrability
  counterpart `circleIntegrable_iff_intervalIntegrable_add`, a general lemma that is new in this
  file (2026-11-24) and belongs in `Mathlib/MeasureTheory/Integral/CircleIntegral.lean`.
- **C3** is stated in the `Function.locallyFinsuppWithin` namespace (where `logCounting` for
  divisors actually lives); the helper `Real.sub_div_le_log_div : (r − ρ)/r ≤ log (r/ρ)` is
  included there. The FMT specialisation is deferred to C4, where characteristic/proximity are
  in scope.

### C1. Concavity: averages of `log⁺`

```lean
/-- Jensen's inequality specialised to circle averages: for nonnegative
circle-integrable `u`, the average of `log⁺ u` is at most `log⁺` of the average,
up to `log 2`. -/
theorem Real.circleAverage_posLog_le_posLog_circleAverage {u : ℂ → ℝ}
    (h₀ : ∀ z ∈ sphere 0 |r|, 0 ≤ u z) (hu : CircleIntegrable u 0 r) :
    circleAverage (log⁺ ∘ u) 0 r ≤ log⁺ (circleAverage u 0 r) + Real.log 2
```

Proof: `log⁺ x ≤ log (1 + x) ≤ log⁺ x + log 2` for `x ≥ 0`; concavity of
`log (1 + ·)` on the closed set `Ici 0` via `ConcaveOn.le_map_average`
(`strictConcaveOn_log_Ioi`, shifted), transported through
`circleAverage_eq_intervalAverage`. Watch the hypotheses of `le_map_average`:
closed target set, a.e. membership, integrability of `u` and `log (1 + u ·)` —
all satisfied here.

### C2. Uniform bound for the singular sum (the exponent-1/2 trick)

```lean
theorem circleIntegrable_iff_intervalIntegrable_add (η : ℝ) :
    CircleIntegrable f c R ↔
      IntervalIntegrable (fun θ ↦ f (circleMap c R (θ + η))) volume 0 (2 * π)

@[fun_prop]
theorem circleIntegrable_norm_sub_const_rpow (hp : -1 < p) :
    CircleIntegrable (‖· - a‖ ^ p) c r

theorem circleAverage_norm_sub_const_rpow_le (hr : r ≠ 0) (hp₁ : -1 < p) (hp₂ : p ≤ 0) :
    circleAverage (‖· - a‖ ^ p) c r ≤ |r| ^ p / (p + 1)
```

Proof: see the note at the top of this section. Consumers need `fun_prop (disch := norm_num)`
to discharge `-1 < -2⁻¹`. This is where the classical proof's `|Σ 1/(z−a)|^{1/2} ≤ Σ |z−a|^{−1/2}`
device pays off: the bound is *uniform in `a`*, unlike the average of `‖·−a‖⁻¹`.

### C3. Unintegrated counting function

```lean
/-- The total mass of a nonnegative divisor on `closedBall 0 ρ`, weighted by
`log (r/ρ)`, is bounded by the logarithmic counting function at radius `r`. -/
theorem Function.locallyFinsupp.sum_toClosedBall_le_logCounting
    {D : locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) (hρ : 1 ≤ ρ) (hρr : ρ < r) :
    (∑ᶠ z, (D.toClosedBall ρ z : ℝ)) * Real.log (r / ρ) ≤ D.logCounting r
```

(Each `z` with `‖z‖ ≤ ρ` contributes at least `D z · log (r/ρ)` to
`logCounting D r = ∑ᶠ z, D.toClosedBall r z * log (r‖z‖⁻¹) + D 0 * log r`;
the origin convention is handled by the compensating summand, cf. the
implementation note in `LogCounting/Basic.lean`.) Then specialize to
`D = (divisor f univ)⁺ + (divisor f univ)⁻` and connect to
`logCounting f 0 + logCounting f ⊤ ≤ 2 · characteristic f ⊤ r + O(1)`
(First Main Theorem). Also needed: `log (R/ρ) ≥ (R − ρ)/R`
(from `Real.log_le_sub_one_of_pos` applied to `ρ/R`), turning `1/log(R/ρ)` into
the error terms `log R + log⁺ (R − ρ)⁻¹`.

### C4. The two-radius estimate (theorem T1)

**✅ DONE (2026-07-08); restructured 2026-09-20.** `ValueDistribution.exists_proximity_logDeriv_le`
is stated as T1, with the harmless strengthening `0 ≤ c` (so that E uses it directly). The proof
in `VD/LLD/LogDerivTwoRadius.lean` (~280 lines, down from ~690) now reads as the textbook argument:

- step 1 is the public corollary `MeromorphicOn.eventually_norm_logDeriv_le` of B6, in
  `PoissonJensenDeriv.lean`;
- steps 2–4 are one general lemma, `circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub` (the
  exponent-`1/2` trick, for circles with arbitrary centre): if `‖F‖` is bounded on the circle by a
  constant `K` plus a finite sum of simple poles `m a / ‖· − a‖` with `m a ≥ 1`, then
  `circleAverage (log⁺ ‖F‖) ≤ log⁺ K + 2 log⁺ (∑ m a) + log⁺ r⁻¹ + 8 log 2`;
- steps 5 and 6 are the private lemmas `circleAverage_abs_log_norm_le` and `finsum_abs_divisor_le`
  (both `≤ 2·T(R) + c_f` with `c_f` the FMT constant), the latter now a five-line wrapper around
  the general `finsum_abs_divisor_ball_mul_log_le`.

The general-interest ingredients live in `VD/LLD/LogDerivEstimates.lean`, grouped by Mathlib
target (see the file's upstreaming notes): `CircleIntegrable.norm`, `circleAverage_mono_codiscreteWithin`
(arbitrary centre), `proximity_add_proximity_inv_eq_circleAverage`, `proximity_le_characteristic`,
`logCounting_le_characteristic`, and `finsum_abs_divisor_ball_mul_log_le` (zeros and poles in
`ball 0 ρ`, weighted by `log (R/ρ)`, are `≤ N(R,0) + N(R,∞)`). Subadditivity of `x ^ p` for
`0 < p ≤ 1` over finite sums (`Real.rpow_sum_le_sum_rpow`) is now in Mathlib. The final constant is
`c := 6 + 24·log 2 + 4·log⁺ c_f`. The degenerate case uses
`Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero`, now in Mathlib, so the T1 file
no longer depends on the Möbius-invariance chain, which has since landed in Mathlib.

Fix `1 ≤ r < R`, set `ρ := (r + R)/2`, `n := ∑ᶠ |divisor f (ball 0 ρ)|`,
`K := (2ρ/(ρ−r)²) · circleAverage |log ‖f ·‖| 0 ρ`. Chain of estimates, each a
lemma-sized step:

1. **A.e. pointwise bound on the circle `|w| = r`** (from B6 + B5):
   `‖logDeriv f w‖ ≤ K + Σᶠ_a |D a| · (‖w − a‖⁻¹ + (ρ−r)⁻¹)`.
2. **Square-root split:** `‖logDeriv f w‖^{1/2} ≤ K^{1/2} + Σ_a |D a| (‖w−a‖^{−1/2} + (ρ−r)^{−1/2})`
   (using `√(x+y) ≤ √x + √y`, `√(mx) ≤ m√x` for integers `m ≥ 1`).
3. **Integrate** with C2:
   `circleAverage ‖logDeriv f ·‖^{1/2} ≤ K^{1/2} + n·(C r^{−1/2} + (ρ−r)^{−1/2})`.
4. **Concavity** (C1, applied to the explicit bound function, whose circle
   integrability is termwise — this avoids any new "rpow of meromorphic norm"
   integrability theory):
   `proximity (logDeriv f) ⊤ r = circleAverage (log⁺ ‖logDeriv f ·‖) 0 r
     = 2 · circleAverage (log⁺ (‖logDeriv f ·‖^{1/2})) 0 r
     ≤ 2 log⁺ (K^{1/2} + n (C r^{−1/2} + (ρ−r)^{−1/2})) + 2 log 2`
   then expand with `posLog_add`, `posLog_mul`, `posLog_rpow`.
5. **Bound `K`:** `circleAverage |log ‖f ·‖| 0 ρ = proximity f ⊤ ρ + proximity f⁻¹ ⊤ ρ
     ≤ 2 · characteristic f ⊤ R + c_f`
   (via `abs_log_eq_posLog_add_posLog_inv`, `proximity_inv`, `m ≤ T`,
   FMT `characteristic_sub_characteristic_inv_le`, and `characteristic_monotoneOn`).
6. **Bound `n`** with C3 at radii `ρ < R`.
7. Collect: everything is `≤ c · (log⁺ (characteristic f ⊤ R) + log R + log⁺ (R−r)⁻¹ + 1)`.

Degenerate case `∀ x, meromorphicOrderAt f x = ⊤`: LHS is `0` for `r ≥ 1`, statement
trivial (see design decision 3).

Estimated size: C1 ≈ 80, C2 ≈ 150, C3 ≈ 80, C4 ≈ 250–350 lines.
Difficulty: C4 medium (long but mechanical once 1–6 are in place).

---

## 6. Work package D — the Borel growth lemma (T2)

**✅ DONE (2026-07-07), now in Mathlib** as
`Mathlib/MeasureTheory/Function/BorelGrowth.lean`; compiled lint-clean, ~120
lines. The proof deviates from the Vitali recommendation below: it slices the bad set `E` into
dyadic pieces `Eₙ = {r ∈ E | 2ⁿ · S a ≤ S r < 2ⁿ⁺¹ · S a}`. Any two points `x ≤ y` of `Eₙ`
satisfy `y − x < (S x)⁻¹ ≤ 2⁻ⁿ` (else monotonicity forces `S y ≥ S (x + (S x)⁻¹) > 2 · S x ≥
2ⁿ⁺¹ · S a > S y`), so `diam Eₙ ≤ 2⁻ⁿ` and `volume E ≤ Σ 2⁻ⁿ = 2 < ∞` by outer-measure
subadditivity (`measure_iUnion_le` + `Real.volume_le_diam`) — no covering lemma, no recursion,
and no measurability argument at all.

*Pure measure theory / real analysis; fully parallel to A–C. Suggested target file
`Mathlib/MeasureTheory/Function/BorelGrowth.lean` (maintainers may prefer another home).*

Statement as in T2 above. Recommended proof: **Vitali covering, no recursion.**

Let `E := {r ≥ a | S (r + (S r)⁻¹) > 2 * S r}` and `g := Real.log ∘ S` (monotone).
For `r ∈ E` set `δ r := (S r)⁻¹ ∈ (0, 1]`; then `g (r + δ r) − g r > log 2`.
- Apply `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` to the balls
  `closedBall (r + δ r / 2) (δ r / 2)`, `r ∈ E`: get a disjoint countable subfamily
  whose 5-fold enlargements cover `E`.
- Disjointness + monotonicity of `g`: ordering the chosen centers `r₁ < r₂ < …`,
  `g (r_{i+1}) ≥ g (r_i + δ r_i) > g (r_i) + log 2`, so `g (r_i) ≥ g (r_1) + (i−1) log 2`,
  i.e. `δ r_i = exp (−g r_i) ≤ 2^{−(i−1)} / S r₁ ≤ 2^{−(i−1)}`.
- Hence `volume E ≤ 5 · Σ δ r_i ≤ 10 < ∞`, giving `Eᶜ ∈ volume.cofinite` and the claim.

Care points: measurability of `E` (S monotone ⇒ measurable; alternatively use outer
measure — `volume E < ∞` does not need measurability if stated via `≤` on the outer
measure of a covering union), and the countable-ordering argument
(disjoint positive-length intervals in `ℝ` are countable and order-isomorphic to a
subset of `ℕ`). Fallback proof: classical greedy recursion (Hayman Lemma 2.4) —
works, but the inductive construction with `sInf` is fiddlier in Lean than Vitali.

Estimated size: 250–350 lines. Difficulty: medium; zero dependencies on A–C.

---

## 7. Work package E — assembly (T3) and corollaries

**✅ DONE (2026-07-08).** Implemented in `VD/LLD/LogDerivLemma.lean` (~240 lines); compiles
lint-clean. `ValueDistribution.isBigO_proximity_logDeriv` (T3) and
`ValueDistribution.isBigO_proximity_logDeriv_of_isBigO_rpow` (finite-order corollary, via
`R := 2r`, no Borel lemma) are stated exactly as planned; the sanity check for `f = Complex.exp`
is included as an `example` (`Complex.logDeriv_exp` already exists in Mathlib). Deviations from
the sketch below: `S := fun r ↦ max 1 (characteristic f ⊤ r)` (arguments swapped, matching
`posLog_eq_log_max_one`); constants are absorbed using `1 ≤ log r` for `r ≥ e`, giving the
explicit big-O constants `c·(3 + 2 log 2)` (T3) and `c·(log⁺ C + ρ⁺ log 2 + log 2 + 2 + ρ⁺)`
(corollary, `ρ⁺ := max ρ 0`); the convenience unfolding with explicit exceptional sets was not
added — `volume.cofinite ⊓ atTop` membership is already idiomatic.

With `S := fun r ↦ max (characteristic f ⊤ r) 1` (monotone on `Ici 1` by
`characteristic_monotoneOn`, `≥ 1`), apply T1 with `R := r + (S r)⁻¹`:

- `log⁺ (R − r)⁻¹ = log (S r) = log⁺ (characteristic f ⊤ r)`;
- `log R ≤ log (r + 1) ≤ log r + log 2` for `r ≥ 1`;
- on the Borel-good set, `characteristic f ⊤ R ≤ S R ≤ 2 * S r`, so
  `log⁺ (characteristic f ⊤ R) ≤ log⁺ (characteristic f ⊤ r) + log 2`;
- absorb constants using `1 ≤ log r` for `r ≥ e` (eventually along `atTop ≥ the inf filter`).

This yields T3 in a ~100-line proof. Corollaries to include in the same file:

```lean
-- no exceptional set for finite order (R := 2r in T1, Borel lemma not needed):
isBigO_proximity_logDeriv_of_isBigO_rpow  -- see §1

-- convenience unfolding for users who prefer explicit exceptional sets:
-- ∃ E, volume E < ⊤ ∧ ∀ᶠ r in atTop, r ∉ E → proximity … r ≤ c * (…)
```

Optional sanity lemmas (cheap, good for the PR description): for `f = Complex.exp`,
`logDeriv f = 1` and the proximity term vanishes; for polynomials, T3 holds with
bounded LHS.

---

## 8. File layout and PR sequencing

All LLD work lives in the self-contained directory `VD/LLD/` (this plan included),
one local file per future Mathlib target:

| # | Local file (`VD/LLD/`) | Mathlib target | Contents | Depends on |
|---|---|---|---|---|
| 1 | *(merged)* | `Analysis/Meromorphic/LogDeriv.lean` | package A (done, in Mathlib) | — |
| 2 | *(merged)* | `Analysis/SpecialFunctions/Log/PosLog.lean` (extend) | `posLog_rpow`, `abs_log_…` (done, in Mathlib) | — |
| 3 | *(merged)* | `MeasureTheory/Function/BorelGrowth.lean` | package D (T2, done, in Mathlib) | — |
| 4 | *(merged)* | `MeasureTheory/Integral/CircleIntegral.lean` (extend) | B1–B3 (done, in Mathlib) | — |
| 5 | `PoissonSchwarzDeriv.lean` ✅ | `Analysis/Complex/JensenFormula.lean` (extend), with the kernel going to `Analysis/Complex/Poisson.lean` and one lemma each to `Analysis/Complex/AbsMax.lean` and `MeasureTheory/Integral/CircleIntegral.lean`; see the file's upstreaming plan | B4 (done, PR-ready) | 4, **Poisson–Jensen chain** |
| 5a | *(merged)* | `Analysis/Complex/CanonicalDecomposition.lean` (extend) | B5: `logDeriv` of the canonical factor and its norm bound, plus `one_lt_norm_canonicalFactor` (PR #43985, in Mathlib) | — |
| 6 | `PoissonJensenDeriv.lean` ✅ | `Analysis/Complex/PoissonJensenDeriv.lean` | B6 + the pointwise estimate `MeromorphicOn.eventually_norm_logDeriv_le` (done) | 1, 5 |
| 7 | *(merged)* | new file `Analysis/SpecialFunctions/Integrals/CircleAverageRpow.lean`; `circleIntegrable_iff_intervalIntegrable_add` in `MeasureTheory/Integral/CircleIntegral.lean` | C2 (done, in Mathlib; C1 is merged into Mathlib, `LogDerivLemma.lean`) | — |
| 7a | *(merged)* | `Analysis/SpecialFunctions/Complex/CircleMap.lean` (extend) | chord lemmas for `circleMap` (PR #43958, in Mathlib) | — |
| 8 | *(merged)* | `…/ValueDistribution/LogCounting/Basic.lean` (extend) | C3 (done, in Mathlib) | — |
| 8a | `LogDerivEstimates.lean` ✅ | seven existing files; see the file's upstreaming plan | C4, general part (done): circle-average monotonicity modulo discrete sets, VD comparison lemmas, zero/pole count in a ball, Jensen's inequality for arbitrary centre, the exponent-`1/2` trick. **PR in preparation** (2026-12-27) on the branch `kebekus/logDerivEstimates` of `../mathlib4` | 7, C1 |
| 9 | `LogDerivTwoRadius.lean` ✅ | `…/ValueDistribution/LogDerivLemma.lean` (part 1) | C4 (T1, done) | 6, 8a |
| 10 | `LogDerivLemma.lean` ✅ | `…/ValueDistribution/LogDerivLemma.lean` (part 2) | E (T3 + corollaries, done) | 3, 9 |

- Items 1–4, 5a, 7, 7a, 8 are merged into Mathlib.
- The **critical path** is the pending Poisson–Jensen upstream chain (the canonical
  decomposition has landed in Mathlib; `PoissonJensen` was merged as PR #42475 on 2026-11-19)
  → 5 → 6 → 9 → 10.
- Every PR stays under ~400 lines. New Mathlib files must use the module system
  (`module` / `public import` / `@[expose] public section`) as in the current
  ValueDistribution files; the local VD copies can stay in classic mode until upstreaming.
- Doc-string style: follow `FirstMainTheorem.lean` (quantitative lemma with explicit
  constant + qualitative `isBigO` corollary; references to [MR886677] and
  Noguchi–Winkelmann [MR3156076]).

Total new code estimate: ≈ 2000–2400 lines of Lean.

## 9. Risks and fallbacks

1. **B6 bookkeeping** (finsums over divisors, codiscrete filters) is the largest single
   proof. Mitigation: it is structurally identical to the existing Poisson–Jensen
   proof; reuse its helper lemmas (`continuousOn_poissonKernel_sphere`,
   `analyticOnNhd_herglotzRieszKernel_compl`, integrability lemmas), all now in Mathlib.
2. **Boundary zeros/poles** (divisor on the sphere). Primary plan: handled by the B4
   special case `h = (· − u)`. Fallback: state B6 only for radii whose sphere carries
   no divisor points (only finitely many bad radii in `[r, R]`), and pick a good `ρ`
   in C4 using monotonicity of `characteristic` — mathematically harmless, slightly
   uglier statement.
3. **Jensen inequality hypotheses** (`ConcaveOn.le_map_average` wants a closed set,
   a.e. membership, two integrabilities). Mitigation: C1 is designed as a standalone
   lemma so the fiddling happens once; apply it to the explicit *bound* function
   (whose integrability is termwise), never to `‖logDeriv f‖^{1/2}` itself.
4. **Borel lemma measurability.** If `E`'s measurability is annoying, phrase the
   conclusion via a measurable superset or outer measure; `volume.cofinite`
   membership only needs *some* finite-measure superset of the bad set.
5. **Upstream latency** of the Poisson–Jensen chain. All other packages (1–4, 7, 8, D)
   are independent; schedule them first while reviews run.

## 10. Milestones

1. **M1** (independent, parallel): packages A, D, B1–B3, C1–C3 compile in VD. Each is
   individually PR-able.
2. **M2**: B4–B6 — differentiated Poisson–Jensen proved (sanity check: `f = id`, `R = 1`
   as above; also `f` a finite Blaschke product where the kernel term vanishes).
3. **M3**: T1 (two-radius estimate) + the finite-order corollary
   (`proximity (logDeriv f) ⊤ =O[atTop] log` — already a citable result).
4. **M4**: T3 assembled; sanity corollaries; upstream PRs for 6, 9, 10.
5. **Post-LLD** (out of scope here, prepares SMT): divisor/`logCounting` bounds for
   `logDeriv f` (simple poles ⇒ `N(r, f′/f) ≤ N̄(r,f,0) + N̄(r,f,∞)`), and
   `m(r, f′/(f − a))` for several targets `a` via T3 + FMT.
