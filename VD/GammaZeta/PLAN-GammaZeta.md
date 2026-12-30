# Plan: The Nevanlinna Functions of the Gamma Function and the Riemann Zeta Function

Working plan for computing the Nevanlinna characteristic, the counting functions and all
deficiencies of Euler's `Γ` and of Riemann's `ζ`. These would be the first transcendental
functions in the project whose characteristic is known (besides `exp`, which falls out of
package B). Prepared 2026-11-30 against the Mathlib checkout in `.lake` (commit
`22acaf0314ab…`, toolchain v4.37.0-rc1). Companion to `VD/SMT/PLAN-SecondMainTheorem.md` (defect
relation, used for `Γ`) and `VD/LLD/PLAN-LogarithmicDerivative.md` (Poisson–Jensen estimates,
reused in package F).

References:

- Ye, *The Nevanlinna functions of the Riemann zeta-function*, J. Math. Anal. Appl. 233 (1999),
  425–435 (Theorem 1 for `ζ`, Theorem 2 in the appendix for `Γ`);
- Edrei–Fuchs, *Bounds for the number of deficient values of certain classes of meromorphic
  functions*, Proc. London Math. Soc. 12 (1962), 315–344, Lemma III (the "lemma on small arcs");
  also in Gol'dberg–Ostrovskii, *Value Distribution of Meromorphic Functions*, Ch. 1 (the
  location "Theorem 7.3" comes from a citation, not checked against the book);
- Titchmarsh, *The Theory of the Riemann Zeta-Function* [Titchmarsh1986], §2.1 (functional
  equation), §9.4 (Riemann–von Mangoldt, for comparison only);
- Ascah-Coallier–Gauthier, *Value distribution of the Riemann zeta function*, Canad. Math.
  Bull. 51 (2008), 334–336 (short proof of `δ(ζ, a) = 0` from the distribution of zeros);
- Steuding, *Value-Distribution of L-Functions*, LNM 1877 (2007), Ch. 7 (Selberg class);
- Liao–Yang, *On some new properties of the gamma function and the Riemann zeta function*,
  Math. Nachr. 257 (2003), 59–66 (follow-up material, §10).

---

## 1. Goal

**Classical statements.** `T`, `m`, `N` are `ValueDistribution.characteristic · ⊤`,
`proximity`, `logCounting`; `δ` is `ValueDistribution.deficiency`; `s = σ + it`, `r = |s|`.

```
(Γ-T)  T(r, Γ) = (r/π)·log r + O(r)                 N(r, Γ) = O(r)
(Γ-δ)  δ(Γ, 0) = δ(Γ, ∞) = 1,   δ(Γ, a) = 0 for a ≠ 0, ∞          (defect relation is sharp)
(ζ-T)  T(r, ζ) = (r/π)·log r + O(r)                 N(r, ζ) = log r
(ζ-∞)  δ(ζ, ∞) = 1
(ζ-0)  N(r, 1/ζ) ≤ (r/π)·log r + O(r)               (Jensen bound for the zeros, no input from
                                                     the theory of ζ beyond the functional equation)
(ζ-a)  m(r, 1/(ζ − a)) = O(r),   N(r, 1/(ζ − a)) = (r/π)·log r + O(r),   δ(ζ, a) = 0   (a ∈ ℂ)
(SA)   ∫_E log⁺|f(re^{iθ})| dθ ≤ C(k)·|E|·(1 + log⁺(1/|E|))·T(kr, f)      (lemma on small arcs)
```

(Γ-T), (Γ-δ) are Ye's Theorem 2, with `O(r)` in place of his `o(r log r)`. (ζ-T), (ζ-∞), (ζ-a)
are Ye's Theorem 1. Two differences to Ye's paper:

- Ye uses the Riemann–von Mangoldt formula for the lower bound in (ζ-T). The plan does not:
  the lower bound comes from the functional equation in the left half-plane. Conversely,
  (ζ-a) for `a = 0` is an integrated form of the main term of Riemann–von Mangoldt.
- Ye proves (ζ-a) outside an exceptional set of radii of finite measure, through
  `m(r, 1/ζ')`, the lemma on the logarithmic derivative and a minimum modulus theorem for
  entire functions of order one. The plan proves it for all `r`, through (SA). The argument
  (§9) is mine and has been checked numerically (§12), but not against the literature.

**What the theorems do and do not say.** The circle `|s| = r` meets the critical strip in two
arcs of angular measure `O(1/r)`. The main term of `T(r, ζ)` is produced by the factor `Γ(1 − s)`
of the functional equation in the left half-plane. Nevanlinna theory is blind to the horizontal
distribution of the zeros; nothing here is related to the Riemann hypothesis.

**Formal targets.** Thirteen headline theorems. All statements in this plan were type-checked
with `sorry` against the pinned Mathlib on 2026-11-30. `Gamma` is written `Complex.Gamma`
wherever both `Real` and `Complex` are open, since `logCounting Gamma` is ambiguous.

```lean
-- (T1) Crude Stirling: two-sided bound for `log ‖Γ‖` in a right half-plane.
theorem Complex.log_norm_Gamma_le {s : ℂ} (hs : 1 ≤ s.re) :
    Real.log ‖Gamma s‖ ≤ s.re * Real.log ‖s‖
theorem Complex.le_log_norm_Gamma {s : ℂ} (hs : 1 ≤ s.re) :
    s.re * Real.log ‖s‖ - 4 * ‖s‖ ≤ Real.log ‖Gamma s‖

-- (T2) Growth of the entire function `1/Γ`: order one, maximal type, precise indicator.
theorem Complex.posLog_norm_inv_Gamma_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    log⁺ ‖(Gamma s)⁻¹‖ ≤ max (-s.re) 0 * Real.log ‖s‖ + 5 * ‖s‖ + 4

-- (T3) Characteristic of `exp` (by-product of package B).
theorem ValueDistribution.characteristic_exp_top {r : ℝ} :
    characteristic Complex.exp ⊤ r = |r| / π

-- (T4) Characteristic of `Γ`, explicit constants.
theorem ValueDistribution.characteristic_Gamma_top_eq_proximity_zero {r : ℝ} (hr : r ≠ 0) :
    characteristic Complex.Gamma ⊤ r = proximity Complex.Gamma 0 r
theorem ValueDistribution.le_proximity_Gamma_top {r : ℝ} (hr : 1 ≤ r) :
    r * Real.log r / π - 4 * r ≤ proximity Complex.Gamma ⊤ r
theorem ValueDistribution.characteristic_Gamma_top_le {r : ℝ} (hr : 1 ≤ r) :
    characteristic Complex.Gamma ⊤ r ≤ r * Real.log r / π + 5 * r + 4
theorem ValueDistribution.isEquivalent_characteristic_Gamma :
    characteristic Complex.Gamma ⊤ ~[atTop] fun r ↦ r * Real.log r / π

-- (T5) Deficiencies of `Γ`.
theorem ValueDistribution.deficiency_Gamma_zero : deficiency Complex.Gamma 0 = 1
theorem ValueDistribution.deficiency_Gamma_top : deficiency Complex.Gamma ⊤ = 1
theorem ValueDistribution.deficiency_Gamma_coe {a : ℂ} (ha : a ≠ 0) :
    deficiency Complex.Gamma a = 0

-- (T6) Growth of `ζ` in the whole plane.
theorem exists_posLog_norm_riemannZeta_le :
    ∃ A, ∀ s : ℂ, 3 ≤ ‖s‖ →
      log⁺ ‖riemannZeta s‖ ≤ max (-s.re) 0 * Real.log ‖s‖ + A * ‖s‖

-- (T7) Lower bound for `ζ` in the left half-plane, uniform in the imaginary part.
theorem rpow_mul_Gamma_mul_min_le_norm_riemannZeta {s : ℂ} (hs : s.re ≤ -1) :
    (2 * π) ^ s.re * Real.Gamma (1 - s.re) * min 1 |s.im| ≤ 48 * ‖riemannZeta s‖

-- (T8) `ζ` is meromorphic with a single, simple pole.
theorem meromorphic_riemannZeta : Meromorphic riemannZeta
theorem ValueDistribution.logCounting_riemannZeta_top {r : ℝ} (hr : 1 ≤ r) :
    logCounting riemannZeta ⊤ r = Real.log r

-- (T9) Characteristic of `ζ`.
theorem ValueDistribution.le_proximity_riemannZeta_top {r : ℝ} (hr : 1 ≤ r) :
    r * Real.log r / π - 4 * r - 7 ≤ proximity riemannZeta ⊤ r
theorem ValueDistribution.exists_characteristic_riemannZeta_top_le :
    ∃ A, ∀ r : ℝ, 3 ≤ r → characteristic riemannZeta ⊤ r ≤ r * Real.log r / π + A * r
theorem ValueDistribution.isEquivalent_characteristic_riemannZeta :
    characteristic riemannZeta ⊤ ~[atTop] fun r ↦ r * Real.log r / π

-- (T10) Infinity is a deficient value of `ζ`; Jensen bound for the zeros.
theorem ValueDistribution.deficiency_riemannZeta_top : deficiency riemannZeta ⊤ = 1
theorem ValueDistribution.exists_logCounting_riemannZeta_zero_le :
    ∃ C, ∀ᶠ r in atTop, logCounting riemannZeta 0 r ≤ r * Real.log r / π + C * r

-- (T11) Lemma on small arcs (Edrei–Fuchs).
theorem ValueDistribution.exists_setIntegral_posLog_norm_le {k : ℝ} (hk : 1 < k) :
    ∃ C, ∀ f : ℂ → ℂ, Meromorphic f → ∀ r : ℝ, 1 ≤ r → ∀ E : Set ℝ, MeasurableSet E →
      E ⊆ Set.Ioc 0 (2 * π) →
      ∫ θ in E, log⁺ ‖f (circleMap 0 r θ)‖
        ≤ C * volume.real E * (1 + log⁺ (volume.real E)⁻¹) * characteristic f ⊤ (k * r)

-- (T12) Every finite value is taken by `ζ` as often as the First Main Theorem allows.
theorem ValueDistribution.isBigO_proximity_riemannZeta_coe (a : ℂ) :
    proximity riemannZeta (a : WithTop ℂ) =O[atTop] id
theorem ValueDistribution.isBigO_logCounting_riemannZeta_coe_sub (a : ℂ) :
    (fun r ↦ logCounting riemannZeta (a : WithTop ℂ) r - r * Real.log r / π) =O[atTop] id

-- (T13) No finite value of `ζ` is deficient.
theorem ValueDistribution.deficiency_riemannZeta_coe (a : ℂ) :
    deficiency riemannZeta (a : WithTop ℂ) = 0
```

### Design decisions (and why)

1. **Work with `1/Γ`, never with the poles of `Γ`.** `fun s ↦ (Gamma s)⁻¹` is entire
   (`Complex.differentiable_one_div_Gamma`), so `T(r, 1/Γ) = m(r, 1/Γ)`, and the First Main
   Theorem gives `T(r, Γ) = T(r, 1/Γ) + log ‖c‖` with trailing coefficient `c = 1` at the origin.
   Hence `T(r, Γ) = m(r, Γ, 0)` exactly (T4), the upper bound for `T` is a pointwise upper bound
   for the entire function `1/Γ` (T2), and `N(r, Γ) = T − m = O(r)` follows from the two bounds
   for `m`. The divisor of `Γ` is never computed. Mathlib's junk value `Γ(−n) = 0` is harmless:
   it makes `(Γ(−n))⁻¹ = 0`, the correct value of the entire function.

2. **Crude Stirling from monotonicity, not from Binet's formula.** All that the leading term of
   `T` needs is `log ‖Γ(s)‖ = σ·log|s| + O(|s|)` for `σ ≥ 1`. Upper bound: `‖Γ(s)‖ ≤ Γ(σ)`
   (integral representation). Lower bound: `σ ↦ ‖Γ(σ + it)‖ / Γ(σ)` is monotone, because each
   factor `(σ + j) / ‖σ + j + it‖` of the quotient of the Euler sequences
   (`Complex.GammaSeq_tendsto_Gamma`) is; at `σ = 1/2` the reflection formula gives
   `‖Γ(1/2 + it)‖² = π / cosh(πt)`. Together with elementary bounds for the real `Γ` this is
   (T1). No Binet integral, no Stirling series, no complex logarithm of `Γ`. A proper Stirling
   formula would be a larger and independent Mathlib project; nothing here should wait for it.

3. **The inequality `‖Γ(s)‖·√cosh(πt) ≥ Γ(σ)` is used twice, in two different ways.** In (T1) it
   only contributes to the `O(|s|)` term. In (T7) it is used at full strength: in the
   functional equation the factor `e^{−π|t|/2}` cancels against `‖sin(πs/2)‖ ≥ sinh(π|t|/2)`, and
   one obtains a lower bound for `‖ζ(s)‖` in `σ ≤ −1` that is *uniform in `t`* away from the real
   axis. This uniformity is what makes the exceptional set in (ζ-a) have measure `O(1/r)` and
   not `O(1/log r)`; with (T1) alone one would only get `m(r, 1/(ζ − a)) = O(r log log r)`.

4. **Error terms `O(r)`, constants explicit where they are free.** `Γ`: all constants explicit
   (T4). `ζ`: the lower bounds are explicit (T7, T9); the upper bounds are existential, because
   they use the supremum of `completedRiemannZeta₀` on a vertical strip, for which Mathlib has
   no value. The constants are not optimized: (T4) is non-trivial only for `log r > 4π`. The
   true second-order terms are recorded in §10 and §12.

5. **No pointwise analysis in the critical strip beyond "finite order".** In the strip
   `−1 ≤ σ ≤ 2` the plan uses `log⁺ ‖ζ(s)‖ = O(|s|)`, which is the same size as the error term;
   the small measure of the arcs is not even needed for (ζ-T). The bound comes from
   `ζ = Λ / Γ_ℝ`, boundedness of `Λ₀` in vertical strips (a general fact about Mellin transforms,
   D1) and (T2). No convexity bound, no Phragmén–Lindelöf, no approximate functional equation.

6. **Riemann–von Mangoldt is neither used nor proved.** (ζ-0) and (T12) for `a = 0` are the
   integrated statement `N(r, 1/ζ) = (r/π)·log r + O(r)`. Third-party Lean developments contain
   Riemann–von Mangoldt with error `O(log T)` (found by web search, not inspected); it is not in
   Mathlib. The point of this plan is the value distribution of `ζ`, not the count of zeros.

7. **Small arcs instead of minimum modulus.** The only place where `‖ζ − a‖` must be bounded
   from below near the critical strip is handled by the lemma on small arcs (T11), a general
   theorem of Nevanlinna theory with a proof by Poisson–Jensen, for which the project has the
   ingredients (`VD/LLD/`). It replaces Ye's exceptional set, his estimate of `m(r, 1/ζ')` and
   Titchmarsh's minimum modulus theorem, none of which is in Mathlib.

8. **Minorants are functions on the whole circle.** Lower bounds for `m` are obtained by
   `circleAverage_mono` against an explicit function `h ≤ log⁺ ‖f‖`, for instance
   `h(z) = (Re z)⁺·log r − 4r`, which is negative where nothing is known. This avoids
   integrals over half-circles and indicator functions. For `ζ` the minorant contains
   `log(|Im z|/r)`, which takes care of the trivial zeros near the negative real axis; since
   `Real.log 0 = 0`, the pointwise inequality fails at `z = ±r` and the integration uses
   `circleAverage_mono_codiscreteWithin` (`VD/LLD/LogDerivEstimates.lean`).

9. **Statement forms.** As in `FirstMainTheorem.lean`: an inequality with explicit constant for
   `1 ≤ r` where available, then `=O[atTop]`, then `~[atTop]`. Deficiencies are derived last.

10. **Scope: `Γ` and `ζ` only.** Dirichlet `L`-functions would follow the same proof
    (`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`), the Selberg class has no
    formalization.
    See §10.

---

## 2. Inventory

### Already available (verified in the 2026-11-30 checkout)

| Ingredient | Name(s) |
|---|---|
| `Γ`, basic | `Complex.Gamma_eq_integral` (`0 < re s`), `Complex.Gamma_add_one`, `Complex.Gamma_conj`, `Complex.Gamma_ofReal`, `Complex.Gamma_ne_zero`, `Complex.Gamma_neg_nat_eq_zero`, `Real.Gamma_eq_integral`, `Real.Gamma_pos_of_pos`, `Real.Gamma_add_one` |
| `Γ`, deeper | `Complex.GammaSeq`, `Complex.GammaSeq_tendsto_Gamma`, `Real.GammaSeq_tendsto_Gamma`, `Complex.Gamma_mul_Gamma_one_sub` (all `z`), `Complex.differentiable_one_div_Gamma`, `Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one`, `Real.convexOn_log_Gamma`, `Real.Gamma_one_half_eq`, `Complex.tendsto_self_mul_Gamma_nhds_zero`, `Meromorphic.Gamma` (`Mathlib/Analysis/Meromorphic/Complex.lean`) |
| `ζ` | `riemannZeta_one_sub` (asymmetric functional equation, `s ≠ −n`, `s ≠ 1`), `zeta_eq_tsum_one_div_nat_add_one_cpow` (`1 < re s`), `riemannZeta_two`, `riemannZeta_def_of_ne_zero` (`ζ = Λ / Γ_ℝ`), `completedRiemannZeta_eq` (`Λ = Λ₀ − 1/s − 1/(1−s)`), `differentiable_completedZeta₀`, `differentiableAt_riemannZeta`, `riemannZeta_ne_zero_of_one_le_re`, `Complex.Gammaℝ_def` |
| `ζ` near `1` | `riemannZeta₁`, `riemannZeta_eq_inv_sub_mul`, `differentiable_riemannZeta₁`, `riemannZeta₁_one` (`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean`) |
| Functional equations, abstract | `WeakFEPair.Λ₀ = mellin P.f_modif`, `WeakFEPair.isStrongFEPair_toStrongFEPair`, `IsStrongFEPair.hasMellin` (convergence at every `s`), `completedHurwitzZetaEven₀ a s = (hurwitzEvenFEPair a).Λ₀ (s / 2) / 2`, `completedRiemannZeta₀ = completedHurwitzZetaEven₀ 0` |
| Integrals | `integral_log_sin_zero_pi` (`∫₀^π log sin = −π·log 2`), `Real.mul_le_sin` (`2/π·x ≤ sin x`), `integral_exp_neg_Ioi` |
| First Main Theorem | `characteristic_sub_characteristic_inv_of_ne_zero` (`= log ‖trailing coefficient‖`), `characteristic_sub_characteristic_inv_le`, `abs_characteristic_sub_characteristic_shift_le`, `proximity_inv`, `logCounting_inv`, `characteristic_monotoneOn`, `logCounting_isBigO_one_iff_analyticOnNhd` |
| Counting | `Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting` (`n(ρ)·log(r/ρ) ≤ N(r)`), `finsum_abs_divisor_ball_mul_log_le` (`VD/LLD/LogDerivEstimates.lean`) |
| Poisson–Jensen | `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt`, `Complex.canonicalFactor`, `re_herglotzRieszKernel_le` (kernel `≤ (R + r)/(R − r)`), `one_lt_norm_canonicalFactor` (Mathlib, `Analysis/Complex/CanonicalDecomposition.lean`) |
| Circle averages | `circleAverage_mono`, `circleAverage_mono_codiscreteWithin`, `circleAverage_norm_sub_const_rpow_le` (Mathlib, `Analysis/SpecialFunctions/Integrals/CircleAverageRpow.lean`), `Real.circleAverage_posLog_le_posLog_circleAverage` (Mathlib, `Analysis/Complex/ValueDistribution/LogDerivLemma.lean`) |
| Deficiency | `deficiency`, `deficiency_nonneg`, `deficiency_eq_one_sub_limsup`, `deficiency_eq_one_of_logCounting_eq_zero`, `sum_deficiency_le` (`VD/SMT/Deficiency.lean`, `VD/MathlibSubmitted/BasicDeficiency.lean`) |

### Missing (= the actual work)

- any bound for `‖Γ(s)‖`, `s` complex: not even `‖Γ(s)‖ ≤ Γ(re s)`. Mathlib has Stirling for
  `n!` only (`Mathlib/Analysis/SpecialFunctions/Stirling.lean`) and
  `Complex.norm_Gamma_le_norm_Gamma_add_one` (A);
- bounds `x^(x−1)·e^(−x) ≤ Γ(x) ≤ x^(x−1)` for real `x` (A);
- the circle averages of `(Re z)⁺` and of `log |Im z|` (B);
- any growth bound for `ζ` or `Λ₀` away from `s = 1`: no bound in vertical strips, no bound in
  `re s ≥ 2` stated as a lemma (D);
- `Meromorphic riemannZeta` and the order of the pole (E);
- the lemma on small arcs (F).

No open Mathlib pull request on Stirling's formula for `Γ`, on Binet's formula or on growth of
`ζ` was found (keyword search on GitHub, 2026-11-30; #44222 concerns the central binomial
coefficient).

---

## 3. Work package A — bounds for the Gamma function ✅ **DONE** (2026-11-30)

*File `VD/GammaZeta/GammaBounds.lean`. Special functions only, no value distribution theory.
Mathlib target: new file `Mathlib/Analysis/SpecialFunctions/Gamma/Bounds.lean`. Independent of
everything else; two pull requests (A1–A3, then A4–A5). About 350 lines.*

*Implementation notes.* All statements below are proved exactly as planned, with the planned
constants (340 lines including docstrings; warning-free under the Mathlib linters, `runLinter`
passes, depends on Mathlib only). Additions and deviations:

- *Extra public lemmas.* The logarithmic forms of A2, `Real.log_Gamma_le_mul_log` and
  `Real.mul_log_sub_le_log_Gamma`, which are what A4 actually uses; and two elementary bounds
  missing from Mathlib, `Real.cosh_le_exp_abs` (`cosh x ≤ exp |x|`) and
  `Complex.norm_sin_le_exp_abs_im` (`‖sin z‖ ≤ exp |im z|`, from `Complex.two_sin`). The latter
  is needed again in package D.
- *A2, upper.* One application of `ConvexOn.slope_mono_adjacent` for `Real.convexOn_log_Gamma`
  at `1 < x < x + 1`, as sketched. *Lower.* As sketched, with `setIntegral_mono_on`,
  `setIntegral_mono_set` and `integral_exp_neg_Ioi`.
- *A3.* The sequence comparison is stated multiplicatively,
  `‖GammaSeq (x + tI) n‖ · GammaSeq y n ≤ ‖GammaSeq (y + tI) n‖ · GammaSeq x n` (private
  lemma), which avoids dividing by `GammaSeq x n`; the factor inequality is checked after
  squaring (`pow_le_pow_iff_left₀`, `Complex.norm_add_mul_I`). The limit is
  `le_of_tendsto_of_tendsto` along `n > 0`. The critical-line identity uses `RCLike.mul_conj`.
- *A4, lower.* The step `σ·log(r/σ) ≤ r/e` of the sketch is replaced by the cruder
  `σ·log(r/σ) ≤ r − σ` (`Real.log_le_sub_one_of_pos`); the constants then add up to
  `1 + 1 + π/2 < 4`, so the planned constant `4` survives.
- *A5.* Two cases instead of three: `0 ≤ re s` through `Γ(s + 1) = s·Γ(s)` and A4 at `s + 1`,
  `re s < 0` through the reflection formula. At the poles, `Γ s = 0` (Mathlib's junk value)
  and the left side is `log⁺ 0 = 0`. In the reflection case `sin(πs) ≠ 0` follows from
  `Γ(s) ≠ 0`, `Γ(1 − s) ≠ 0` and `Gamma_mul_Gamma_one_sub`. The estimate
  `(1 − σ)·log ‖1 − s‖ ≤ (−σ)·log r + r + 1` uses `log(1 + r) − log r ≤ 1/r` and `−σ ≤ r`.
- *Lean trivia.* `log⁺` needs `open scoped Real`; without it, `log⁺ ‖…‖` inside
  `namespace Complex` parses as `Complex.log` followed by the lattice positive part and fails
  with "failed to synthesize `PosPart (ℂ → ℂ)`". `GammaSeq` lives in
  `Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean`, which `BohrMollerup.lean` does not
  import. `Real.pi_gt_three` is in `Mathlib/Analysis/Real/Pi/Bounds.lean`, not imported;
  `Real.one_le_pi_div_two` and `Real.pi_le_four` suffice.

```lean
-- A1
theorem Complex.norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re
-- A2
theorem Real.Gamma_le_rpow_sub_one {x : ℝ} (hx : 1 ≤ x) : Real.Gamma x ≤ x ^ (x - 1)
theorem Real.rpow_sub_one_mul_exp_neg_le_Gamma {x : ℝ} (hx : 0 < x) :
    x ^ (x - 1) * rexp (-x) ≤ Real.Gamma x
-- A3
theorem Complex.norm_Gamma_div_Gamma_re_le {x y : ℝ} (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ‖Gamma (x + t * I)‖ / Real.Gamma x ≤ ‖Gamma (y + t * I)‖ / Real.Gamma y
theorem Complex.norm_Gamma_one_half_add_mul_I_sq (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ ^ 2 = π / Real.cosh (π * t)
theorem Complex.Gamma_re_le_norm_Gamma_mul_sqrt_cosh {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Real.Gamma s.re ≤ ‖Gamma s‖ * √(Real.cosh (π * s.im))
-- A4 = (T1), A5 = (T2): see §1.
```

Proof sketches.

- *A1.* `Gamma s = ∫ t in Ioi 0, exp (−t) * t ^ (s − 1)`; `norm_integral_le_integral_norm` and
  `Complex.norm_cpow_eq_rpow_re_of_pos`; compare with `Real.Gamma_eq_integral`.
- *A2, upper.* `f := log ∘ Γ` is convex on `(0, ∞)` with `f 1 = 0` and `f (x + 1) − f x = log x`.
  The slope over `[1, x]` is at most the slope over `[x, x + 1]`: `f x / (x − 1) ≤ log x`.
  One application of the three-slope inequality for `Real.convexOn_log_Gamma`; `x = 1` separately.
- *A2, lower.* `Γ(x + 1) ≥ ∫_x^∞ t^x e^(−t) dt ≥ x^x ∫_x^∞ e^(−t) dt = x^x e^(−x)`, then divide by
  `x`.
- *A3, monotonicity.* For `n ≠ 0`,
  `‖GammaSeq (x + t·I) n‖ / GammaSeq x n = ∏_{j ≤ n} (x + j) / ‖x + j + t·I‖`, since
  `‖n ^ (x + t·I)‖ = n ^ x`. Each factor `u ↦ u / √(u² + t²)` is monotone on `u > 0`. Pass to the
  limit with `GammaSeq_tendsto_Gamma` on both levels (`Γ(x) > 0`).
- *A3, the critical line.* `Γ(1/2 + it)·Γ(1/2 − it) = π / sin(π/2 + iπt) = π / cosh(πt)`
  (`Gamma_mul_Gamma_one_sub`, `Complex.sin_add`, `Complex.cos_mul_I`) and
  `Γ(1/2 − it) = conj Γ(1/2 + it)` (`Gamma_conj`). Corollary with `Real.Gamma_one_half_eq`.
- *A4.* Let `σ = re s ≥ 1`, `r = ‖s‖ ≥ σ`. Upper: `‖Γ s‖ ≤ Γ(σ) ≤ σ^(σ−1) ≤ r^σ`. Lower:
  `log ‖Γ s‖ ≥ (σ − 1)·log σ − σ − (π/2)·|t|`, using `√cosh(x) ≤ e^(|x|/2)`. Then
  `σ·log r − (σ − 1)·log σ = σ·log(r/σ) + log σ ≤ r/e + r`, because `x·log(1/x) ≤ 1/e` on
  `(0, 1]`. The constants add up to `1/e + 2 + π/2 < 4`.
- *A5.* Three regions, `r = ‖s‖ ≥ 1`. `σ ≥ 1`: `log ‖Γ‖⁻¹ ≤ 4r` by A4. `0 < σ < 1`:
  `1/Γ(s) = s / Γ(s + 1)` and A4 at `s + 1`, giving `≤ 5r + 3`. `σ ≤ 0`: reflection
  `1/Γ(s) = sin(πs)·Γ(1 − s) / π` (true for all `s`, also at the poles),
  `‖sin(πs)‖ ≤ e^(π|t|)`, A4 at `1 − s`, and
  `(1 − σ)·log ‖1 − s‖ ≤ (−σ)·log r + r + 1`; total `(−σ)·log r + (π + 1)·r + 1`.

Remark. `Real.Gamma_le_rpow_sub_one` and its partner say `(x − 1)·log x − x ≤ log Γ(x) ≤
(x − 1)·log x`; the true value is `(x − 1/2)·log x − x + O(1)`. They are far from Stirling, but
suffice for every `O(r)` in this plan.

---

## 4. Work package B — two circle averages, and `exp` ✅ **DONE** (2026-11-30)

*File `VD/GammaZeta/CircleAverageHalfPlane.lean`. Mathlib targets:
`Mathlib/MeasureTheory/Integral/CircleAverage.lean` (averages),
`Mathlib/Analysis/Complex/ValueDistribution/` (the characteristic of `exp`). About 150 lines.*

```lean
theorem Real.circleAverage_max_re_zero (r : ℝ) :
    circleAverage (fun z : ℂ ↦ max z.re 0) 0 r = |r| / π
theorem Real.circleAverage_max_neg_re_zero (r : ℝ) :
    circleAverage (fun z : ℂ ↦ max (-z.re) 0) 0 r = |r| / π
theorem Real.circleAverage_log_abs_im {r : ℝ} (hr : r ≠ 0) :
    circleAverage (fun z : ℂ ↦ Real.log |z.im|) 0 r = Real.log |r| - Real.log 2
-- (T3)
theorem ValueDistribution.characteristic_exp_top {r : ℝ} :
    characteristic Complex.exp ⊤ r = |r| / π
```

- The first two are `(2π)⁻¹ ∫₀^{2π} max (r·cos θ) 0 dθ = |r|/π`; the third is
  `log |r| + (2π)⁻¹·2·∫₀^π log sin` with `integral_log_sin_zero_pi`.
- (T3): `log⁺ ‖exp z‖ = max z.re 0` (`Complex.norm_exp`, `Real.posLog_eq_log_max_one` or a case
  split), and `logCounting exp ⊤ = 0` because `exp` is entire. This is the example announced in
  the module docstring of `VD/SMT/Deficiency.lean` ("formalizing this example requires computing
  `T(r, exp) = r / π`"); `δ(exp, 0) = δ(exp, ∞) = 1` follows from
  `deficiency_eq_one_of_logCounting_eq_zero` and should be added there.

*Implementation notes (2026-11-30).* ✅ **DONE.** All four statements proved as planned (145
lines; warning-free under the Mathlib linters, `runLinter` passes, depends on Mathlib only).
Deviations from the sketches:

- *Positive part of `re`.* `circleAverage_abs_radius` reduces to `|r|`, and
  `circleAverage_eq_integral_add (-(π/2))` rotates the circle so that the real part becomes
  `|r|·sin θ`. Then `∫₀^{2π} = ∫₀^π + ∫_π^{2π}` with `integral_sin` on the first piece; the
  integrand vanishes on the second. No `|cos|`, no periodicity argument.
- *Negative part of `re`.* No integral: `circleMap 0 (−r) θ = −circleMap 0 r θ`, so the
  average of `max (−re z) 0` at radius `r` is that of `max (re z) 0` at radius `−r`.
- *`log |im z|`.* No integral, and `integral_log_sin_zero_pi` is not used. On the circle of
  radius `|r|`, `‖z − r‖·‖z + r‖ = 2|r|·|im z|` (checked after squaring, a one-line
  `linear_combination`), hence `log |im z| = log ‖z − r‖ + log ‖z + r‖ − log |r| − log 2` at
  *every* point of the circle, including `z = ±r`, where both sides vanish with Mathlib's
  convention `log 0 = 0` (two-case check, so no codiscreteness argument). Both `±r` lie on the
  circle, so `circleAverage_log_norm_sub_const_of_mem_closedBall` gives `log r` for each term;
  circle integrability is `fun_prop`.
- *(T3).* `logCounting exp ⊤ = 0` from `MeromorphicOn.AnalyticOnNhd.divisor_nonneg` (note the
  namespace) for `analyticOnNhd_cexp`; `log⁺ (exp x) = max x 0` by `Real.posLog_apply` and
  `Real.log_exp`.
- *Deficiencies of `exp`.* Moved to package C: the file of package B depends on Mathlib only,
  and importing `VD/SMT/Deficiency.lean` here (or this file there) would reverse the intended
  dependency direction. The file of package C imports both.

---

## 5. Work package C — the Nevanlinna functions of `Γ` ✅ **DONE** (2026-11-30)

*File `VD/GammaZeta/GammaCharacteristic.lean`. Depends on A, B; the deficiencies depend on
`VD/SMT/Deficiency.lean`. Mathlib target: new file
`Mathlib/Analysis/Complex/ValueDistribution/Gamma.lean`, the deficiencies after the defect
relation is upstream. About 250 lines.*

Statements: (T4), (T5) of §1, and

```lean
theorem ValueDistribution.logCounting_Gamma_zero : logCounting Complex.Gamma 0 = 0
theorem ValueDistribution.logCounting_Gamma_top_le {r : ℝ} (hr : 1 ≤ r) :
    logCounting Complex.Gamma ⊤ r ≤ 9 * r + 4
theorem ValueDistribution.isBigO_characteristic_Gamma_sub :
    (fun r ↦ characteristic Complex.Gamma ⊤ r - r * Real.log r / π) =O[atTop] id
-- moved here from package B
theorem ValueDistribution.deficiency_exp_zero : deficiency Complex.exp 0 = 1
theorem ValueDistribution.deficiency_exp_top : deficiency Complex.exp ⊤ = 1
```

Proof sketches.

- *No zeros.* `meromorphicOrderAt Γ z = −meromorphicOrderAt Γ⁻¹ z ≤ 0`, because `Γ⁻¹` is analytic
  (`meromorphicOrderAt_inv`, `AnalyticAt.meromorphicOrderAt_nonneg`). So the zero divisor
  vanishes.
- *`T = m(·, 0)`.* `characteristic_sub_characteristic_inv_of_ne_zero` with trailing coefficient
  `1`: near `0`, `Γ(z) = z⁻¹·Γ(z + 1)` with `Γ(1) = 1`
  (`AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE` or
  `tendsto_self_mul_Gamma_nhds_zero`). Then `T(r, Γ⁻¹) = m(r, Γ, 0) + N(r, Γ, 0)` and the
  previous item.
- *Lower bound for `m(r, Γ)`.* Minorant `h(z) = max z.re 0 · log r − 4r ≤ log⁺ ‖Γ z‖` on
  `‖z‖ = r ≥ 1`: for `re z ≥ 1` this is A4; for `re z < 1` the left side is at most
  `log r − 4r < 0`. `circleAverage_mono` and B.
- *Upper bound for `T(r, Γ)`.* Integrate A5 over the circle; B.
- *`N(r, Γ)`.* `N = T − m ≤ 9r + 4`.
- *Deficiencies.* `δ(Γ, 0) = 1` from `deficiency_eq_one_of_logCounting_eq_zero`. `δ(Γ, ∞) = 1`
  from `deficiency_eq_one_sub_limsup` and `N(r, Γ) / T(r, Γ) → 0`. `δ(Γ, a) = 0`:
  `sum_deficiency_le` for `S = {0, ⊤, a}` and `deficiency_nonneg`. The transcendence hypothesis
  `log =o[atTop] characteristic Γ ⊤` comes from the equivalence in (T4).

*Implementation notes (2026-11-30).* All statements proved as planned, with the planned
constants, plus `deficiency_exp_zero` and `deficiency_exp_top` (moved here from B); 260 lines,
warning-free, `runLinter` passes. Deviations:

- *`T = m(·, 0)`.* The First Main Theorem is applied to `1/Γ`, not to `Γ`: the trailing
  coefficient of `1/Γ` at `0` is `1`, by
  `AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE`
  with `n = 1`, `g = 1/Γ(· + 1)` and `Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one`,
  which holds everywhere (no punctured neighborhood needed). No analysis of `Γ` near its pole.
- *Asymptotics with main term `r·log r/π`.* Four public lemmas, reused in package E:
  `tendsto_mul_log_div_pi_atTop`, `isLittleO_id_mul_log_div_pi`, `isLittleO_log_mul_log_div_pi`,
  `isEquivalent_mul_log_div_pi_of_isBigO_sub`. Package E therefore imports C.
- *Integrability.* Continuous minorants and majorants are made circle integrable through a
  private wrapper around `ContinuousOn.circleIntegrable'`; `CircleIntegrable.const_smul` does
  not unify with `fun z ↦ c • f z` in `rw`.
- *Lean trivia.* `open Real` makes `Gamma` ambiguous; the file uses `open Real hiding Gamma`.
  `AnalyticOnNhd.divisor_nonneg` lives in namespace `MeromorphicOn`.

---

## 6. Work package D — growth of `ζ` ✅ **DONE** (2026-11-30)

*File `VD/GammaZeta/ZetaGrowth.lean`. Depends on A. Mathlib targets: D1 in
`Mathlib/Analysis/MellinTransform.lean` and `Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean`;
D2–D5 in a new file `Mathlib/NumberTheory/LSeries/RiemannZetaBounds.lean`. About 400 lines.*

```lean
-- D1
theorem norm_mellin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    {a b : ℝ} (ha : MellinConvergent f a) (hb : MellinConvergent f b) {s : ℂ}
    (has : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖mellin f s‖ ≤ (∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ ((a : ℂ) - 1) • f t‖)
      + ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ ((b : ℂ) - 1) • f t‖
theorem WeakFEPair.exists_norm_Λ₀_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : WeakFEPair E) (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C
theorem exists_norm_completedRiemannZeta₀_le (a b : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ C
-- D2
theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 * 2 ^ (-s.re)
theorem le_norm_riemannZeta_sub_one {s : ℂ} (hs : 6 ≤ s.re) :
    2 ^ (-s.re) / 2 ≤ ‖riemannZeta s - 1‖
-- D3 = (T6), D4 = (T7): see §1.
-- D5
theorem tendsto_rpow_neg_mul_Gamma_one_add :
    Tendsto (fun x : ℝ ↦ (2 * π) ^ (-x) * Real.Gamma (1 + x)) atTop atTop
```

Proof sketches.

- *D1.* For `a ≤ σ ≤ b` and `t > 0`, `t^(σ−1) ≤ t^(a−1) + t^(b−1)`. So
  `‖t^(s−1) • f t‖ ≤ ‖t^(a−1) • f t‖ + ‖t^(b−1) • f t‖`, and the right side is integrable by
  hypothesis. For `Λ₀ = mellin P.f_modif`, convergence at every real point is
  `(P.isStrongFEPair_toStrongFEPair.hasMellin _).1`. Transfer to `completedRiemannZeta₀` through
  `s ↦ s / 2`. Boundedness in vertical strips is the standard hypothesis of converse theorems;
  the lemma is of independent interest for Mathlib.
- *D2.* `ζ(s) − 1 = Σ_{n ≥ 2} n^(−s)` and `n^(−σ) ≤ n^(−2)·2^(−(σ−2))` give
  `‖ζ(s) − 1‖ ≤ 4·(π²/6 − 1)·2^(−σ) ≤ 3·2^(−σ)` (`riemannZeta_two`). In particular
  `1/4 ≤ ‖ζ(s)‖ ≤ 7/4` for `σ ≥ 2`. Second statement: split off `n = 2`; the tail is at most
  `9·(π²/6 − 5/4)·3^(−σ) ≤ 3.6·3^(−σ) ≤ 2^(−σ)/2` for `σ ≥ 5`.
- *D3 = (T6).* Three regions, `r = ‖s‖ ≥ 3`. `σ ≥ 2`: D2. `−1 ≤ σ ≤ 2`:
  `ζ(s) = (Λ₀(s) − 1/s − 1/(1 − s))·π^(s/2)·(Γ(s/2))⁻¹`; the first factor is bounded by D1, the
  second by `π`, the third by A5 at `s/2` (`‖s/2‖ ≥ 1`), which gives `O(r)`. `σ ≤ −1`:
  `riemannZeta_one_sub` at `1 − s` (real part `≥ 2`, hypotheses satisfied):
  `ζ(s) = 2^s·π^(s−1)·Γ(1 − s)·cos(π(1 − s)/2)·ζ(1 − s)`, with `‖cos‖ ≤ e^(π|t|/2)`, D2, and
  `log ‖Γ(1 − s)‖ ≤ (1 − σ)·log ‖1 − s‖ ≤ (−σ)·log r + r + 1` by A4.
- *D4 = (T7).* Same formula, lower bounds: `‖2^s·π^(s−1)‖ = (2π)^σ / π`,
  `‖cos(π(1 − s)/2)‖ = ‖sin(πs/2)‖ ≥ sinh(π|t|/2)`, `‖Γ(1 − s)‖ ≥ Γ(1 − σ) / √cosh(πt)` (A3),
  `‖ζ(1 − s)‖ ≥ 1/4` (D2). The function `φ(t) = sinh(π|t|/2) / √cosh(πt)` satisfies
  `φ(t) ≥ 0.46·min 1 |t|` (for `|t| ≥ 1`: `≥ (1 − e^(−π))/2`; for `|t| ≤ 1`: `sinh x ≥ x` and
  `cosh(πt) ≤ cosh π < 11.6`). Constant: `4π / 0.46 < 28`. Numerically the constant has a
  factor of about `16` to spare (§12).
- *D5.* `Γ(1 + x) ≥ (x/e)^x` by A2, so the function is at least `(x / (2πe))^x`.

*Implementation notes (2026-11-30).* All statements proved, 470 lines, warning-free, `runLinter`
passes. Changed statements:

- *D2, lower bound:* `6 ≤ re s` instead of `5 ≤ re s`. Both bounds of D2 now come from one
  private estimate `‖ζ(s) − 1 − 2^(−s)‖ ≤ 4·3^(−σ)` for `σ ≥ 2` (tail `Σ_{n≥3} n^(−σ)`, compared
  termwise with `9·3^(−σ)/n²`, summed with `hasSum_zeta_two` and `π < 3.15`). The comparison
  `4·3^(−σ) ≤ 2^(−σ)/2` needs `(3/2)^σ ≥ 8`, which fails at `σ = 5`. G only needs some `ρ`.
- *D4 = (T7):* constant `48` instead of `28`. The proof does not estimate `φ(t)` separately on
  `|t| ≤ 1` (that needed `cosh π < 11.6`, i.e. numerical bounds for `exp`). Instead
  `sinh(u) = e^u·(1 − e^(−2u))/2 ≥ √cosh(2u)·(1 − e^(−2u))/2`, so the factors `√cosh(πt)` cancel
  exactly, and `1 − e^(−π|t|) ≥ π|t|/(1 + π|t|) ≥ (3/4)·min 1 |t|` (from `1 + x ≤ eˣ`, `π > 3`).
  The constant is `32π/3 ≤ 48`.
- *New public lemmas.* `norm_riemannZeta_mem_Icc` (`1/4 ≤ ‖ζ s‖ ≤ 7/4` for `2 ≤ re s`), used in
  D3, D4, E. In package A: `Complex.norm_cos_le_exp_abs_im`, `Complex.abs_sinh_im_le_norm_sin`
  (`|sinh (im z)| ≤ ‖sin z‖`, via `‖sin z‖² = sin² x + sinh² y`), and
  `Complex.one_sub_re_mul_log_norm_one_sub_le`, the estimate
  `(1 − σ)·log ‖1 − s‖ ≤ (−σ)·log ‖s‖ + ‖s‖ + 1`, factored out of A5 (whose proof now uses it).
- *D1.* `WeakFEPair.exists_norm_Λ₀_le` needs no `CompleteSpace`. `completedRiemannZeta₀ s` is
  `(hurwitzEvenFEPair 0).Λ₀ (s / 2) / 2` by `rfl`.
- *D3.* Constant `A = log⁺((|C| + 1)·π) + 10`, where `C` bounds `Λ₀` on `−1 ≤ σ ≤ 2`. All three
  regions bound `‖ζ‖` by a product first and then use `Real.posLog_mul`; no logarithm of a
  possibly vanishing factor is taken.
- *D5.* Through `log`: `log((2π)^(−x)·Γ(1 + x)) ≥ x` for `x ≥ 2π·e³`, from
  `Real.mul_log_sub_le_log_Gamma` at `1 + x`.
- *Lean trivia.* `Real.posLog_le_posLog` takes `-1 ≤ x`, not `0 ≤ x`; `Real.posLog_eq_log`
  rewrites the first `log⁺` it finds, so pass `(x := …)`. Numerals in rpow inequalities need
  type ascriptions (`(4 : ℝ) * (3 : ℝ) ^ (-σ)`), else `HPow ℕ ℝ ℕ`.

---

## 7. Work package E — the Nevanlinna functions of `ζ` ✅ **DONE** (2026-11-30)

*File `VD/GammaZeta/ZetaCharacteristic.lean`. Depends on A, B, D. Mathlib targets:
`meromorphic_riemannZeta` and the order at `1` next to `Meromorphic.Gamma` in
`Mathlib/Analysis/Meromorphic/Complex.lean` (or in `ZetaAsymp.lean`, where `riemannZeta₁`
lives); the rest in a new file `Mathlib/Analysis/Complex/ValueDistribution/RiemannZeta.lean`.
About 250 lines.*

Statements: (T8), (T9), (T10) of §1, and

```lean
theorem meromorphicOrderAt_riemannZeta_one : meromorphicOrderAt riemannZeta 1 = -1
theorem ValueDistribution.isBigO_characteristic_riemannZeta_sub :
    (fun r ↦ characteristic riemannZeta ⊤ r - r * Real.log r / π) =O[atTop] id
```

Proof sketches.

- *Meromorphy.* `ζ(s) = (s − 1)⁻¹·riemannZeta₁ s` for `s ≠ 1` with `riemannZeta₁` entire and
  `riemannZeta₁ 1 = 1`. Hence meromorphic, order `−1` at `1`, analytic elsewhere. The pole
  divisor is the indicator of `{1}`, and `N(r, ζ) = log(r/1)` for `r ≥ 1`. The value
  `riemannZeta 1` is junk and plays no role.
- *Upper bound for `T`.* Integrate (T6) over the circle of radius `r ≥ 3`; B; add `log r`.
- *Lower bound for `m`.* From (T7) and A2, for `σ ≤ −1`,
  `log ‖ζ(s)‖ ≥ (−σ)·log r − (1/e + 1 + log 2π)·r − (1 + log 28) + log (min 1 |t|)`,
  using `(−σ)·log(r/(−σ)) ≤ r/e` again. Minorant on the whole circle, `r ≥ 1`:
  `h(z) = max (−z.re) 0 · log r − 4r − 5 + log(|z.im| / r)`. For `σ > −1` the first term is at
  most `log r ≤ r`, so `h ≤ 0`. Integrate with `circleAverage_mono_codiscreteWithin` (the
  inequality fails at `z = ±r`, see design decision 8) and B: the average of `h` is
  `r·log r/π − 4r − 5 − log 2`.
- *`δ(ζ, ∞) = 1`.* `N(r, ζ) / T(r, ζ) = log r / T(r, ζ) → 0`.
- *Zeros.* `N(r, ζ, 0) ≤ T(r, ζ⁻¹) = T(r, ζ) + O(1)`.

*Implementation notes (2026-11-30).* All statements proved, 300 lines, warning-free,
`runLinter` passes. Changed statement: `le_proximity_riemannZeta_top` has `− 7` instead of
`− 6`. Deviations:

- *Minorant.* `h(z) = log r · max (−re z) 0 − (4r + 6 + log r) + log |im z|`, with
  `log |im z|` rather than `log(|im z|/r)`, so that its average is B's
  `circleAverage_log_abs_im`; its integrability is the new public lemma
  `Real.circleIntegrable_log_abs_im` in package B (on the circle `|im z| = ‖(z − r)(z + r)/(2r)‖`,
  then `circleIntegrable_congr`). Constants: `log Γ(1 + a) ≥ a·log r − r − 1` (sharper than the
  sketch: the terms `±a` cancel), `log 2π ≤ 3`, `log 48 ≤ 5` (both from `Real.log_two_lt_d9`).
- *Codiscreteness.* Only `z = −r` must be excluded (`compl_singleton_mem_codiscreteWithin`); at
  `z = r` the minorant is negative. On `σ ≤ −1`, `z ≠ −r` forces `im z ≠ 0`.
- *Poles.* `(divisor ζ univ)⁻ = Function.locallyFinsuppWithin.single 1 1`, then
  `logCounting_single_eq_log_sub_const`; meromorphy at `1` by `MeromorphicAt.congr` with
  `(s − 1)⁻¹ · riemannZeta₁ s`.
- *Zeros.* With `characteristic_sub_characteristic_inv_le` and `logCounting_le_characteristic`
  (`VD/LLD/LogDerivEstimates.lean`).

---

## 8. Work package F — the lemma on small arcs

*File `VD/GammaZeta/SmallArcs.lean`. General Nevanlinna theory, independent of A–E; reuses
`VD/LLD/LogDerivEstimates.lean` and `VD/MathlibSubmitted/`. Mathlib target: new file
`Mathlib/Analysis/Complex/ValueDistribution/SmallArcs.lean`. About 400 lines. The lemma has
other classical uses (deficient values of functions of finite order, spread relation,
Edrei–Fuchs ellipse theorem).*

```lean
-- F1: Poisson–Jensen inequality for `log⁺`, zeros dropped.
theorem posLog_norm_le_proximity_add_finsum {f : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hf : MeromorphicOn f (closedBall 0 R)) (hw : w ∈ ball 0 R) (h₂w : AnalyticAt ℂ f w) :
    log⁺ ‖f w‖ ≤ (R + ‖w‖) / (R - ‖w‖) * circleAverage (log⁺ ‖f ·‖) 0 R
      + ∑ᶠ b, ((divisor f (ball 0 R))⁻ b : ℝ) * Real.log (2 * R / ‖w - b‖)
-- F2: one logarithmic singularity, integrated over a small set of angles.
theorem setIntegral_posLog_div_norm_circleMap_sub_le {r : ℝ} (hr : 0 < r) (b : ℂ) {E : Set ℝ}
    (hE : MeasurableSet E) (hE' : E ⊆ Set.Ioc 0 (2 * π)) :
    ∫ θ in E, log⁺ (r / ‖circleMap 0 r θ - b‖)
      ≤ volume.real E * (1 + Real.log (2 * π) + log⁺ (volume.real E)⁻¹)
-- F3 = (T11): see §1.
```

Proof sketches.

- *F1.* `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt` at `w`, where the trailing
  coefficient is `f w` if `f w ≠ 0` (if `f w = 0` the claim is trivial, the right side being
  nonnegative). Poisson kernel `≤ (R + ‖w‖)/(R − ‖w‖)` and `log ≤ log⁺` for the integral; the
  zeros contribute `≤ 0` (`one_lt_norm_canonicalFactor`); for the poles
  `‖canonicalFactor R b w‖ ≤ 2R / ‖w − b‖`. The analytic case, for an arbitrary centre and
  without the hypothesis `f w ≠ 0`, is `AnalyticOnNhd.log_norm_le_mul_circleAverage_posLog_norm` in
  `VD/MathlibPending/ProximityBounded.lean`.
- *F2.* With `b = |b|·e^(iβ)`, `‖r·e^(iθ) − b‖ ≥ r·|sin(θ − β)|`, so the integrand is at most
  `−log |sin(θ − β)|`. For `λ ≥ 0`,
  `∫_E g ≤ λ·|E| + ∫₀^{2π} (g − λ)⁺ ≤ λ·|E| + 2π·e^(−λ)`, the last step by `sin θ ≥ 2θ/π`;
  take `λ = log(2π/|E|)`. Alternative with existing tools and a slightly worse constant:
  `log⁺ x = 2·log⁺ √x`, Jensen's inequality for the concave function `log (1 + ·)` on `E`, and
  `circleAverage_norm_sub_const_rpow_le` at `p = −1/2`, as in
  `circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub`.
- *F3.* `R := √k·r`, `R' := k·r`. Integrate F1 over `E` (the hypothesis of F1 fails on a
  finite set of angles only). First term: `|E|·(√k + 1)/(√k − 1)·m(R, f)`, and
  `m(R, f) ≤ T(R, f) ≤ T(kr, f)` by `characteristic_monotoneOn`. Poles: each contributes at
  most `|E|·(1 + log(4π√k) + log⁺(1/|E|))` by F2, and their number in `ball 0 R` is at most
  `N(R', f) / log(R'/R) ≤ 2·T(kr, f) / log k` (`sum_toClosedBall_le_logCounting`, needs
  `1 ≤ R`). This gives `C = (√k + 1)/(√k − 1) + 2·(1 + log(4π√k)) / log k`; the classical
  constant is `6k/(k − 1)`. The value is to be confirmed during implementation, the statement is
  existential.

Implementation notes. The set `E` lives in the parameter interval `Ioc 0 (2π)`, matching
`circleAverage = (2π)⁻¹ • ∫ θ in 0..2π, …`. The function `x ↦ x·(1 + log⁺ x⁻¹)` is monotone on
`[0, ∞)`; this is needed whenever only an upper bound for `volume E` is known, and should be a
lemma next to (T11).

---

## 9. Work package G — the finite values of `ζ`

*File `VD/GammaZeta/ZetaValues.lean`. Depends on D, E, F. Mathlib target: the file of package
E. About 250 lines.*

Statements: (T12), (T13) of §1, and

```lean
-- G1: away from the strip, `ζ` stays away from `a`.
theorem exists_le_norm_riemannZeta_sub_of_le_re (a : ℂ) :
    ∃ c > 0, ∃ ρ : ℝ, ∀ s : ℂ, ρ ≤ s.re → c * 2 ^ (-s.re) ≤ ‖riemannZeta s - a‖
theorem exists_one_le_norm_riemannZeta_sub_of_re_le (a : ℂ) :
    ∃ ρ : ℝ, ∀ s : ℂ, s.re ≤ -ρ → 1 ≤ |s.im| → 1 ≤ ‖riemannZeta s - a‖
-- G2: the exceptional arcs are short.
theorem volume_setOf_abs_cos_lt_le {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real {θ ∈ Set.Ioc 0 (2 * π) | |Real.cos θ| < ε} ≤ 2 * π * ε
theorem volume_setOf_abs_sin_lt_le {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real {θ ∈ Set.Ioc 0 (2 * π) | |Real.sin θ| < ε} ≤ 2 * π * ε
```

Proof sketches.

- *G1, right.* For `a ≠ 1`: `‖ζ(s) − a‖ ≥ ‖1 − a‖ − 3·2^(−σ) ≥ ‖1 − a‖/2` for large `σ` (D2). For
  `a = 1`: the second statement of D2, with `c = 1/2`, `ρ = 6`. The factor `2^(−σ)` is needed
  for `a = 1` only.
- *G1, left.* (T7) with `|t| ≥ 1` gives `‖ζ(s)‖ ≥ (2π)^σ·Γ(1 − σ)/48`, which tends to infinity as
  `σ → −∞` by D5; choose `ρ` such that it exceeds `‖a‖ + 1`.
- *G2.* `|cos θ| ≥ (2/π)·dist(θ, π/2 + πℤ)` (`Real.mul_le_sin`), so the set lies in two
  intervals of length `π·ε` (three pieces inside `Ioc 0 (2π)` for `sin`).
- *(T12), proximity.* Fix `a`, take `c, ρ` from G1. For `r` large let
  `E_r := {θ | |r·cos θ| < ρ} ∪ {θ | |r·sin θ| < 1}`; `volume E_r ≤ 2π(ρ + 1)/r`. Off `E_r`:
  either `σ ≥ ρ` and `log⁺ ‖(ζ − a)⁻¹‖ ≤ log⁺ c⁻¹ + r·log 2`, or `σ ≤ −ρ`, `|t| ≥ 1` and
  `log⁺ ‖(ζ − a)⁻¹‖ = 0`. On `E_r`: (T11) with `k = 2` for `f = (ζ − a)⁻¹`, whose characteristic
  is `T(2r, ζ) + O(1) = O(r log r)` by both parts of the First Main Theorem; the contribution is
  `O((1/r)·log r·r·log r) = O(log² r)`. Total `O(r)`.
- *(T12), counting.* `N(r, ζ, a) = T(r, ζ) − m(r, ζ, a) + O(1)`.
- *(T13).* `m(r, ζ, a) / T(r, ζ) → 0`, so the `liminf` in the definition is a limit.

Remark. For `a ≠ 1` the argument gives `m(r, 1/(ζ − a)) = O(log² r)`. For `a = 1` the term
`r·log 2` is real: numerically `m(r, 1/(ζ − 1)) ≈ (log 2/π)·r` (§12). The value `1 = ζ(+∞)` is
not deficient, but it is distinguished at second order.

---

## 10. Out of scope, and follow-ups

1. **Second-order terms.** Stirling's formula with error `O(1)` would give (heuristic
   computation, confirmed numerically in §12, not part of this plan)
   ```
   T(r, Γ) = (r/π)·log r + (1 − 2/π)·r + O(r / log r)
   T(r, ζ) = (r/π)·(log r − 2 − log 2π + π/2) + O(log r)
   ```
   The second line agrees with Riemann–von Mangoldt: the non-trivial zeros contribute
   `(r/π)·(log r − 2 − log 2π)` to `N(r, 1/ζ)`, the trivial zeros `r/2`. Needs a real Stirling
   formula for `log ‖Γ‖`, uniform in half-planes.
2. **Unintegrated counting.** `n(r) ~ (r/π)·log r` for the `a`-points in `‖s‖ ≤ r` follows from
   (T12) by a standard Tauberian step (monotonicity of `n`); error term `O(r·√(log r))`.
3. **Dirichlet `L`-functions.** For primitive `χ` the same proof gives
   `T(r, L(χ, ·)) = (r/π)·log r + O(r)`, from
   `DirichletCharacter.IsPrimitive.completedLFunction_one_sub` and D1 for the corresponding
   `WeakFEPair`. Dedekind zeta functions and the Selberg class
   (degree `d`: main term `(d/π)·r·log r`, Steuding Thm 7.9) have no base in Mathlib.
4. **The `a`-points of `Γ`.** `N(r, Γ, a) ~ (r/π)·log r` for `a ≠ 0` needs
   `m(r, 1/(Γ − a)) = o(r log r)`, which is (T5) plus the First Main Theorem only up to
   `liminf`; the full statement would use (T11) as in package G.
5. **Uniqueness theorems.** "Two `L`-functions sharing a value counting multiplicities are
   equal" (Steuding), B. Q. Li's theorems, Han–Liu–Wang: need the five-value machinery (next
   milestone of the project) and the Selberg class.
6. **Algebraic differential equations.** Hölder's theorem (`Γ` satisfies no algebraic
   differential equation over `ℂ(z)`), its extension by Bank–Kaufman to coefficients with
   `T(r, a) = o(r)`, and Liao–Yang for `ζ`. These would be applications of
   `VD/AlgebraicDependence/` (Clunie, Mohon'ko) once differential polynomials exist (§10 of that
   plan). (T4) and (T9) supply the growth input.
7. **Not planned.** Anything about the critical strip: zero-free regions, Riemann–von Mangoldt
   with `O(log T)`, Bohr–Jessen, universality.

---

## 11. Dependencies, order of work, pull requests

```
A (Γ bounds) ──┬──> C (Γ: T, N, δ) <── B (circle averages, exp)
               │                         │
               └──> D (ζ growth) ──> E (ζ: T, N, δ(∞)) ──┐
                                                         ├──> G (ζ: finite values)
F (small arcs; independent, uses VD/LLD) ────────────────┘
```

Suggested order: A1–A3, A4–A5, B, C (first milestone: `Γ` complete), D, E (second milestone:
Ye's Theorem 1, parts (1) and half of (2)), F, G.

Pull requests to Mathlib, each independent of the project unless noted:

| # | Content | Target |
|---|---|---|
| 1 | A1–A3: `‖Γ(s)‖ ≤ Γ(re s)`, real bounds, monotonicity, `‖Γ(1/2 + it)‖²` | `SpecialFunctions/Gamma/Bounds.lean` (new) |
| 2 | A4–A5: crude Stirling, growth of `1/Γ` | same file |
| 3 | B: circle averages; `T(r, exp) = r/π` | `CircleAverage.lean`, `ValueDistribution/` |
| 4 | D1: `norm_mellin_le`, `Λ₀` bounded in vertical strips | `MellinTransform.lean`, `AbstractFuncEq.lean` |
| 5 | E: `meromorphic_riemannZeta`, order at `1` | `Meromorphic/Complex.lean` |
| 6 | D2–D5: bounds for `ζ` | `LSeries/RiemannZetaBounds.lean` (new) |
| 7 | F: lemma on small arcs | `ValueDistribution/SmallArcs.lean` (new); after the estimates of `VD/LLD/LogDerivEstimates.lean` are upstream |
| 8 | C, E, G: Nevanlinna functions of `Γ`, `ζ` | `ValueDistribution/Gamma.lean`, `ValueDistribution/RiemannZeta.lean` (new); deficiencies after the defect relation is upstream |

Total size, rough: 2000 lines.

---

## 12. Numerical checks (2026-11-30)

Done with `scipy` (`loggamma`; `ζ` by Euler–Maclaurin for `σ ≥ 1/2` and the functional equation
for `σ < 1/2`), on random samples and on circles with 40 000 to 200 000 points. They are
sanity checks of the statements, not part of any proof.

- A2, A3, A4, A5: no violation. A4: `log ‖Γ‖ − σ·log|s|` ranges in `[−1.6·|s|, 0)` on the sample
  (bound: `−4·|s|`). A5: `(log⁺ ‖1/Γ‖ − (−σ)⁺·log|s|) / |s| ≤ 1.6` (bound: `5 + 4/|s|`).
- `Γ`: `(T(r, Γ) − (r/π)·log r)/r = 0.455, 0.421, 0.406` at `r = 10², 10³, 10⁴`, decreasing
  slowly towards `1 − 2/π = 0.363`; `N(r, Γ)/r = 1.014, 1.003, 1.000`.
- `ζ`: `T(r, ζ) − (r/π)·(log r − 2 − log 2π + π/2) = 2.8, 3.8, 5.3, 6.7` at
  `r = 10.3, 30.7, 100.2, 300.4`, about `1.15·log r`; `m(r, 1/ζ) < 0.02` for `r ≥ 30`.
- (T6): `(log⁺ ‖ζ‖ − (−σ)⁺·log r)/r ≤ 0.06` on these circles. (T7): the quotient
  `28·‖ζ(s)‖ / ((2π)^σ·Γ(1 − σ)·min 1 |t|)` is at least `e^2.8 ≈ 16`. The minorant of package E
  holds with large margin.
- (T12): `m(r, 1/(ζ − 1)) = 6.77, 22.33` at `r = 30.7, 100.2`, against `(log 2/π)·r = 6.77,
  22.11`; `m(r, 1/(ζ − a)) ≈ 0.27, 0.00, 0.00` for `a = 0.5 + 0.3i, −2, 3 + 4i`, independent of
  `r`.
