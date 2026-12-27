# Jireh Loreaux Review Rulebook

Distilled from **442 review comments on Stefan Kebekus's mathlib PRs** (reviewer
`j-loreaux`): 324 comments across 46 PRs harvested 2026-07, plus 118 comments across
14 PRs (#40957–#46608) harvested 2026-12-27. The next refresh only needs comments
created after 2026-12-27. This is the authoritative catalog that
the `autoJireh` skill checks against. Each rule has: how to **detect** it, the
**fix**, and an auto-apply **confidence**:

- **MECHANICAL** — safe to auto-fix (formatting, spacing, typos, within-file string swaps).
- **SEMI** — auto-fix then verify with `lake build`; revert if it breaks. Often needs a small proof tweak or call-site update.
- **JUDGMENT** — naming/design/API decisions. Do **not** silently edit: report it in Jireh's voice with a proposed diff and let the human decide.

---

## 1. Naming conventions

### 1.1 `eventuallyLE`/`eventuallyLT`/`eventuallyEq`, not `eventually_le` — SEMI
- **Detect:** a name containing `_eventually_le`/`_eventually_lt`/`_eventually_eq` whose statement uses `≤ᶠ[…]`, `<ᶠ[…]`, `=ᶠ[…]`.
- **Fix:** `counting_top_add_eventually_le` → `counting_top_add_eventuallyLE`. ("This is how we refer to `≤ᶠ[filter]`.") String rename + update call sites. (PR 31581)

### 1.2 Primes `'` to distinguish similar decls, never subscripts `₁`/`₂` — JUDGMENT
- **Detect:** declaration names ending in a digit subscript `₁ ₂ …`.
- **Fix:** `…_off_countable₁` → `…'`, but "more informative names are always better" — prefer a descriptive rename. (PR 34458, 34482)

### 1.3 `_fun` marks the pointwise/lambda variant, immediately before the operation — JUDGMENT/SEMI
- **Detect:** `add_fun`, `fun_iteratedFDerivWithin_sum_apply`, or a hand-written `fun z ↦ f z + g z` lemma.
- **Fix:** `circleAverage_add_fun` → `circleAverage_fun_add`. If the target name is already taken, rename the pre-existing one (in a separate PR). (PR 31556, 36214)

### 1.4 Zero-function naming: `_zero` = applied, `_fun_zero` = eta-expanded — SEMI
- **Detect:** `_zero_fun`, `iteratedFDeriv_zero_fun`.
- **Fix:** `iteratedFDerivWithin_zero_fun` → `iteratedFDerivWithin_zero`; eta-expanded variant → `iteratedFDerivWithin_fun_zero`. Delete "Eta-expanded version…" docstrings once renamed. (PR 36214)

### 1.5 Name component order must match the statement (`_add_top`, not `_top_add`) — JUDGMENT
- **Detect:** operation/eval-point tokens out of statement order.
- **Fix:** `proximity_top_add_le` → `proximity_add_top_le`; `proximity_top_sum_le` → `proximity_sum_top_le`. (PR 31556, 31581)

### 1.6 `_of_top` (adding a top-order function) not `_top` (adding literal `⊤`) — JUDGMENT
- **Detect:** `_add_top_left`/`_add_top_right` where nothing literally `⊤` is added.
- **Fix:** `meromorphicOrderAt_add_top_left` → `meromorphicOrderAt_add_of_top_left`. ("since you aren't really adding `⊤`.") (PR 31581)

### 1.7 Hypotheses go at the end via `_of_…` — JUDGMENT
- **Detect:** a hypothesis token appears before the subject or as a bare suffix.
- **Fix:** `continuousOn_smul` → `smul_of_continuousOn`; `mem_codiscreteWithin_subsingleton` → `mem_codiscreteWithin_of_subsingleton`; `divisor_subset_finiteSupport` → `divisor_support_finite_of_subset`. (PR 38581, 39566, 40191, 37477)

### 1.8 Sign/order conditions: `lt_zero`/`pos`/`eq_zero`, never `neg` — JUDGMENT
- **Detect:** `_neg_`/`_pos_`/`_zero_` naming an order/sign condition, especially `neg`.
- **Fix:** `…_of_neg_meromorphicOrderAt` → `…_of_meromorphicOrderAt_lt_zero` ("We don't use `neg` so it doesn't get confused with `-`"); `_of_pos_…` → `_of_meromorphicOrderAt_pos`; `_of_zero_…` → `_of_meromorphicOrderAt_eq_zero`. (PR 38581)

### 1.9 Use the full/correct head symbol matching the real declaration — JUDGMENT/SEMI
- **Detect:** name uses a shortened or wrong concept vs. the statement.
- **Fix:** `counting_*` → `logCounting_*`; `logCounting_const_zero` → `logCounting_zero`; use the real decl name (`meromorphicTrailingCoeffAt`). Public lemmas "should definitely use the full name." (PR 31053, 31581, 32311, 38581)

### 1.10 `_iff` lemmas: `X_eq_zero_iff`, not `zero_X_iff`; orient the `↔` naturally — JUDGMENT
- **Detect:** `zero_<thing>_iff`, or an `↔` whose name reads backwards.
- **Fix:** `zero_canonicalFactor_iff` → `canonicalFactor_eq_zero_iff`; turn `meromorphicAt_iff_meromorphicAt_add` around so the hypothesis side is natural. (PR 31262, 37477)

### 1.11 Name direction must match the equality's direction — JUDGMENT
- **Detect:** `X_eq_Y` whose statement is `Y = X`. Fix: flip statement or rename. (PR 38500)

### 1.12 Property spelled out: `_support_finite`, not `_finiteSupport` — JUDGMENT
- **Fix:** `divisor_sphere_finiteSupport` → `divisor_sphere_support_finite`. (PR 37477)

### 1.13 Evaluation lemma is `_apply`, not `_eval`; `_apply_self` at the defining point — JUDGMENT
- **Fix:** `single_eval` → `single_apply`; `canonicalFactor_eval_center` → `canonicalFactor_apply_self`. (PR 34919, 36264)

### 1.14 Defs are lowerCamelCase; namespace ℂ-specific defs in `Complex` — JUDGMENT
- **Detect:** a `def`/`noncomputable def` with an UpperCamelCase name (not a type/Prop); ℂ-specific decls outside `Complex`.
- **Fix:** `CanonicalFactor` → `canonicalFactor`; `Poisson` → `poisson`; put them in `Complex`. (PR 35399, 36264)

### 1.15 Avoid overly generic def names — JUDGMENT
- **Fix:** `poisson` → `poissonKernel`. If a concept appears in a lemma name but nowhere in its statement, introduce a bespoke def. "I think the `factorizedRational` name is very confusing given that there is no declaration with that name! … it should get a `def` (potentially an `abbrev`) so that there is something to hang your hat on." (PR 35399, 42475)

### 1.16 No `aux` in a name unless the decl is `private` — JUDGMENT
- **Fix:** make it `private`, or drop `aux` and give a real name. (PR 35399, 36264)

### 1.17 Structure fields drop the subject prefix — SEMI
- **Fix:** `f_meromorphicOn` → `meromorphicOn`; `g_ne_zero` → `ne_zero`. (PR 37477)

### 1.18 Namespace for dot notation; subject type's namespace first — JUDGMENT/SEMI
- **Detect:** a lemma about `IsOpen`/`HarmonicOnNhd`/etc. not in that namespace; `Subject.foo_of_bar` where `Bar.foo` gives dot notation.
- **Fix:** `PerfectSpace.preperfect_of_isOpen` → `IsOpen.preperfect`. "Trying to use dot notation uncovered an error in naming!" (PR 36278, 37371, 33889)

### 1.19 Lowercase proper nouns mid-name — JUDGMENT
- **Fix:** `countable_of_Lindelof_of_discrete` — "the `L` should be lower case." (PR 32675)

### 1.20 Deprecation aliases must target the actual new name — SEMI
- **Fix:** point `@[deprecated] alias old := new` at the correct renamed decl; move pre-existing renames into a separate PR with deprecations (script in `scripts/`). (PR 36214, 31581)

### 1.21 `_eq_` for equalities, `_iff_` for `↔` — JUDGMENT
- **Detect:** a name containing `_iff_` whose statement is an `=` (or `_eq_` on an `↔`).
- **Fix:** `meromorphicOrderAt_const_smul_iff_meromorphicOrderAt` (an equality) → `meromorphicOrderAt_const_smul_eq_meromorphicOrderAt`. (PR 41303)

### 1.22 Avoid names that collide with unrelated existing declarations — JUDGMENT
- **Detect:** a new def whose name equals, up to case, an existing mathlib decl with a different meaning.
- **Fix:** `trunc` → `truncate`, "so that there is no possible confusion for `Trunc`, which is totally unrelated." (PR 41809)

### 1.23 Fix Lean 3 legacy names you touch, with a deprecation — SEMI
- **Detect:** snake_case fragments of camelCase concepts (`has_fpower_series` vs `HasFPowerSeriesAt`) in a decl the PR edits.
- **Fix:** `HasFPowerSeriesAt.has_fpower_series_dslope_fslope` → `HasFPowerSeriesAt.dslope_fslope` + `@[deprecated]` alias. (PR 43888)

### 1.24 File names: a file of basic definitions is `Defs.lean` — JUDGMENT
- **Fix:** `Deficiency/Basic.lean` → `Deficiency/Defs.lean` when the file mainly introduces the definitions. (PR 46608)

---

## 2. `Set.univ` / `∈ univ` / `⊤` handling

### 2.1 Omit `∈ univ` — SEMI
- **Detect:** `∀ z ∈ univ, P z` / `∀ z ∈ Set.univ, …`.
- **Fix:** `(h : ∀ z ∈ univ, meromorphicOrderAt f z ≠ ⊤)` → `(h : ∀ z, meromorphicOrderAt f z ≠ ⊤)`. "This will require fixing the proof ever so slightly." Applies throughout. (PR 30494)

### 2.2 Prefer `Set.univ` over `⊤` for sets — SEMI
- **Detect:** `⊤ : Set X`, `top_eq_univ`, `univ_mem` reached via `⊤`. "generally it's better to use `Set.univ` instead of `⊤` for sets." (PR 34919)

### 2.3 Repeated `MeromorphicOn f Set.univ` is a design smell — JUDGMENT
- **Fix:** open a Zulip thread for a `Meromorphic f := MeromorphicOn f Set.univ` predicate (like `Continuous`/`ContinuousOn`/`ContinuousAt`). Until then, name a general `… ∩ U` lemma `…_inter` + a `univ` convenience lemma. In a bare theorem in the `MeromorphicOn` namespace prefer `theorem measurable …` over `theorem meromorphic_measurable …`. (PR 30494, 31581, 32675)

### 2.4 Don't add `…_meromorphicOn_univ` convenience lemmas — JUDGMENT
- **Fix:** drop them; use `Meromorphic.meromorphicOn` / supply the implicit. (PR 33152)

---

## 3. Proof style & tactics

### 3.1 `gcongr` for monotonicity/congruence of inequalities — SEMI
- **Detect:** `apply add_le_add`, `mul_le_mul_*`, `div_le_div_*`, chains of `le_trans`, componentwise case splits.
- **Fix:** replace with `gcongr`. "This isn't just to golf. I want to make sure you know about the existence of this tactic." Also tag your own monotonicity lemmas `@[gcongr]`. (PR 33704, 30494, 35399)

### 3.2 `grw` to rewrite through inequalities — SEMI
- **Fix:** `grw [norm_add_le, ← norm_sub_norm_le]` instead of manual `le_trans`/`calc` rewrites. (PR 36938)

### 3.3 Existing library lemmas over ad-hoc `have … := by ring; rw` — SEMI
- **Detect:** a local `have {A B C D : ℝ} : … := by ring` then `rw [this]`.
- **Fix:** `rw [add_add_add_comm]`. Search for the named lemma. (PR 30494)

### 3.4 `simpa [...] using e` over `simp only [...]; exact e` — SEMI
- **Detect:** `simp only [...]` (or `simp`) on its own line, then `exact …`.
- **Fix:** `simpa only [characteristic, Pi.add_apply] using add_nonneg …`. If the simp only applies defeqs, drop it entirely and give the term (`:= add_nonneg …`, no `by`). "`simpa` is helpful when you want to construct a term, but both that term and/or the goal need to be simplified before they match." (PR 33889, 36938, 37477)

### 3.5 Non-terminal `simp`/`norm_num` is a smell; state intermediate goals — JUDGMENT
- **Detect:** `norm_num [...]` mid-proof (it silently calls `simp`), back-to-back `simp`, `simp; …; rw; ring` chains.
- **Fix:** insert a `suffices`/`calc` giving simp an explicit target (`simp + ring` at the very end is fine). (PR 35399, 36938)

### 3.6 `calc` blocks for readability and to pin the goal — SEMI
- **Detect:** repeated `.trans`/`le_trans`, or one long `rw` doing everything.
- **Fix:** rewrite as a `calc` (optionally with `grw`). "calc blocks tell Lean exactly what the goal is [and] improve readability." (PR 36938, 35399, 41496)

### 3.7 `suffices` for the natural intermediate step — SEMI
- **Fix:** `suffices ∀ z, 0 ≤ …`; `suffices ∀ z w, exp (F z) = exp (F w) by grind`. (PR 35399, 35640, 36938)

### 3.8 Terminal tactic in a sequence: `exact`, not `apply` — SEMI
- **Detect:** a bullet/sequence ending in `apply foo` that closes the goal.
- **Fix:** `apply meromorphicNFAt_prod …` → `exact meromorphicNFAt_prod …`. "We generally end terminal tactics within a sequence with `exact` instead of `apply`." (PR 36597, 36938)

### 3.9 `refine … ?_` over `apply … _`; name the holes — SEMI
- **Detect:** `apply foo _ _`; unnamed `?_` where order matters.
- **Fix:** `refine foo (U := …) … ?_`; named holes `?meas ?int` with `case meas => …`. "when `apply` uses `_`, it's not clear whether Lean can infer the underscore or whether that's the argument being supplied." (PR 40191, 37477, 41952, 41496)

### 3.10 Introduce variables inline in `refine`/`apply` — SEMI
- **Detect:** `apply foo` then `intro x hx`.
- **Fix:** `apply circleAverage_congr_sphere fun z hz ↦ ?_`. You can also bind vars in `have (z) (hz : z ∈ U) : … := …`. (PR 34482, 37477, 38581, 36597)

### 3.11 `by_cases!` combines `by_cases` + `rw [not_not]`; `by_contra!` — SEMI
- **Fix:** `by_cases! hz : z ∉ U`; `by_contra! hInf`. (PR 32311, 40957)

### 3.12 `obtain (rfl | h) := eq_or_ne …` over `by_cases` + `subst` — SEMI
- **Fix:** `obtain (rfl | h₂z) := eq_or_ne z w`. (PR 37477, 35399, 36264)

### 3.13 Don't squeeze `grind`/`simp` without a reason — SEMI
- **Fix:** `grind only [ne_of_mem_sphere, …]` → `grind [ne_of_mem_sphere]`. "we probably don't want to squeeze `grind` calls without a reason (for the same reason we don't squeeze `simp`)." (PR 34482)

### 3.14 Feed `grind` the right lemmas over manual arithmetic — SEMI
- **Fix:** `grind [logCounting_le, log_nonneg, logCounting_nonneg]`. (PR 35399, 36597, 40957, 41952)

### 3.15 `positivity` (with the right scope open) over manual nonneg/pos chains — SEMI
- **Detect:** `apply mul_nonneg …; apply add_nonneg …`, `div_pos …`, `integral_nonneg fun …`.
- **Fix:** `positivity`. For ℂ, `open scoped ComplexOrder in`. (PR 35399, 38500, 36264)

### 3.16 Avoid unnecessary case splits with careful lemma/inequality choice — SEMI
- **Fix:** e.g. `rw [← circleAverage_abs_radius]; exact … (by simpa) …`. "If you're just slightly more careful with your inequalities, you can avoid the case split." (PR 30494, 34482, 35399, 36938)

### 3.17 `filter_upwards` one-liner `with … using …` — SEMI
- **Detect:** `filter_upwards [...]` then `exact fun _ hr ↦ …`.
- **Fix:** `filter_upwards [Filter.eventually_ge_atTop 1] with r hr using foo …`. (PR 33704, 36938)

### 3.18 `conv_lhs`/`conv_rhs` over `conv => left/right` — MECHANICAL
- **Fix:** `conv => right; …` → `conv_rhs => …`. (PR 37477)

### 3.19 Define functions point-fully to avoid beta reduction — JUDGMENT
- **Fix:** `def herglotzRiesz (c w z : ℂ) : ℂ := …` instead of `:= fun z ↦ …`. (PR 35399)

### 3.20 `convert`/`congr! n` over hand-massaging subterms — SEMI
- **Fix:** `convert foo using 1`; `congr! 1; ring`. (PR 35399, 40696, 41496)

### 3.21 Combine identical branches with `all_goals`/`<;>` — SEMI
- **Fix:** `all_goals simpa [h] using locallyFinsuppWithin.logCounting_mono (by positivity)`. (PR 33889, 30494)

### 3.21a Identical `cases a with | top | coe` branches → `cases a <;>` — SEMI
- **Detect:** `cases a with | top => … | coe a₀ => …` (or `induction`/`rcases`) where both branches run the same argument, differing only in `foo_top` vs `foo_coe`. Jireh's single most repeated new comment (6× in PR 41809).
- **Fix:** `cases a <;> simpa [proximity_top, proximity_coe] using circleAverage_nonneg_of_nonneg fun _ _ ↦ posLog_nonneg`. Add `attribute [local simp] foo_top foo_coe` right after the case lemmas so the `simpa` list shrinks further. For longer shared tails use `cases a` + `all_goals` with an indented block. "You don't have to use `cases a with` if you want the same argument to apply to both." (PR 41809)

### 3.22 Restructure statements to enable `fun_prop`/`aesop`; give Lean type info — JUDGMENT
- **Fix:** e.g. `DifferentiableOn.diffContOnCl` to turn a goal into `fun_prop`; factor a `have`/`calc` to avoid a large `simp only`. (PR 35399, 35640)

### 3.23 `obtain rfl : x = y := by …` instead of `have h : x = y` + `simp [h]`/`subst` — SEMI
- **Fix:** `obtain rfl : D = 0 := by ext u; …` then `simp [factorizedRational]`. "you can use `obtain rfl` when your `have` is an equality like this." (PR 42475)

### 3.24 Terminal `ring`, not `ring_nf`; `mod_cast`, not `by exact_mod_cast` — SEMI
- **Detect:** `ring_nf` closing a goal; `:= by exact_mod_cast h`.
- **Fix:** `ring`; `:= mod_cast h`. (PR 42475, 42020)

### 3.25 No `show … by ext; simp` / `show … from funext …` inside `rw` — SEMI
- **Detect:** `rw [show A = B by …]`, `rw [show F = (F · ) from rfl]`, `change` to unfold a pointwise form.
- **Fix:** find the library lemma (try `exact?`/`rw?`): `rw [← smul_eq_mul]`, `rw [Finset.prod_fn]`, `rw [Pi.pow_def]`. "found with `exact?`." (PR 42475, 41684)

### 3.26 `congr! with i hi` instead of `Finset.sum_congr rfl` + `intro` — SEMI
- **Detect:** `apply Finset.sum_congr rfl; intro i hi` (likewise `prod_congr`, `finsum_congr`).
- **Fix:** `congr! with i hi`, or `congr! 3 with i hi i hi <;> simp`. (PR 41684, 41496)

### 3.27 Support/subset side goals by `simp +contextual` — SEMI
- **Detect:** `intro i hi; simp only [mem_mulSupport] at hi; …; intro h; apply hi; change …; rw […]` proving `support … ⊆ …` or a `mulSupport` inclusion.
- **Fix:** `simp +contextual [Set.subset_def, not_imp_not, Pi.one_def]`; or the term `fun _ ↦ mt fun h ↦ by simp [h]`. (PR 41684, 42475)

### 3.28 One `filter_upwards` with all the facts — SEMI
- **Detect:** two `filter_upwards` in a row, or `filter_upwards` followed by a separate eventual fact.
- **Fix:** `filter_upwards [h₁.filter_mono …, h₂, self_mem_codiscreteWithin _] with z hz h₁z h₂z`. (PR 42475)

### 3.29 Multi-way case splits in one `obtain` — SEMI
- **Detect:** `rcases le_or_gt …`/nested `obtain h | h` on cardinalities or shapes of a set.
- **Fix:** `obtain (rfl | ⟨a, rfl⟩ | hs) : s = ∅ ∨ (∃ a, s = {a}) ∨ s.Nontrivial := by grind [Finset.Nonempty.exists_eq_singleton_or_nontrivial]` then `case inl | inr.inl => …`. (PR 42020)

### 3.30 `#s` over `s.card`; drop type ascriptions Lean can infer — SEMI
- **Detect:** `s.card` / `Finset.card s` (with `open Finset`); `(… : ℝ)` ascriptions on the first line of a `calc` or where the other side already forces the coercion; `(by linarith : (0 : ℝ) ≤ …)` that `positivity` closes.
- **Fix:** `#s`; omit the ascription. "you don't need to specify the type ahead of time for a `calc`, because Lean can figure it out." (PR 42020)

### 3.31 Know the lesser-known tactics and induction principles — SEMI
- `apply_rules [sub, inv, smul, analyticWithinAt_id, analyticWithinAt_const]` to assemble analyticity/continuity terms instead of building them by hand (PR 43888).
- `peel h with x hx t htx ht` to strip matching `∀/∃` layers (PR 41809).
- `finprod_induction` for properties preserved by `∏ᶠ` (PR 42475).
- In `Finset.induction`: `rw [Finset.forall_mem_insert] at hf hn` and use `hf.left`/`hf.right`, instead of rebuilding `∀ i ∈ s, …` via `mem_insert_of_mem` (PR 44629).
- `suffices h : P from …` to state the analytic core first (PR 43888).

### 3.32 Don't define data with tactics — JUDGMENT
- **Detect:** `def … := by by_cases h : a = ⊤ …`, `by cases …` / `if … then … else` on `WithTop`/`Option` inside a `def`.
- **Fix:** define via the recursor, e.g. `WithTop.recTopCoe`, "so that you're not defining data using the tactic monad"; proofs then need no `lift a to E` (`cases a` suffices). (PR 41809)

### 3.33 Inline single-use `have`s that only package a rewrite — SEMI
- **Origin:** Stefan's own preference (2026-12-27), not a harvested comment; consistent with Jireh's suggestions, which put such lemmas directly into the `rw` (PR 42475, 41684).
- **Detect:** `have e : A = B := lemma args` (or `:= by rw […]`), where `e` is used exactly once, as `rw [e]`, `rw [e] at h` or `simp [e]`.
- **Fix:** delete the `have` and rewrite where it was used: `rw [posLog_rpow (…) (by norm_num)] at e₄`; merge a `by rw […]` body into the consuming `rw […]`.
- **Keep the `have` when:** it is used more than once; it states an intermediate *inequality* or step that a closing `linarith`/`calc`/`gcongr` combines (these outline the proof, see 3.5–3.7); its written-out type is needed for elaboration (`mod_cast`, `simpa … using`); or it is picked up implicitly from the context by `fun_prop`, `positivity`, `gcongr` or `assumption`.

---

## 4. Attributes

### 4.1 `protected` when a name shadows a root decl — SEMI
- **Detect:** a lemma named `deriv`/`measurable`/etc. in a namespace + later `_root_.deriv` disambiguation.
- **Fix:** `protected theorem deriv …` removes the need for `_root_.deriv`; likewise `protected lemma id : Meromorphic (id : 𝕜 → 𝕜)`. Once protected, drop leftover `_root_.` qualifiers ("Is that `_root_.` necessary?"). (PR 32385, 33117, 42570)

### 4.2 Don't `@[simp]` when it forces simp to discharge side goals — JUDGMENT
- **Detect:** `@[simp]` on a lemma with a hypothesis like `0 < n`, `Set.Finite s`, or a non-canonical LHS.
- **Fix:** drop `@[simp]`. "it makes `simp` try to solve `0 < n` as a side goal." (PR 36214, 38581, 36673)

### 4.3 `@[to_fun]` to auto-generate the pointwise (`_fun_`) variant — SEMI
- **Fix:** tag the base lemma `@[to_fun]` (or `@[to_fun (attr := simp)]`) and delete the manual copy. Verify the generated name with `@[to_fun?]`, hovering, or `whatsnew in`. When the auto-generated name is wrong, give it manually: `@[to_fun MeromorphicOn.logDeriv_fun_prod_eventuallyEq]` — "Can you not do this with `@[to_fun]` with manual naming?" Be consistent across a file: he asks why only some lemmas got `to_fun` variants. (PR 35256, 36214, 40533, 41303, 41684)

### 4.4 `@[fun_prop]` only on genuine transition theorems — JUDGMENT
- **Detect:** `@[fun_prop]` where the base predicate isn't itself `fun_prop`; asymmetric tagging.
- **Detect (also):** `@[fun_prop]` on a lemma with a hypothesis mentioning a variable absent from the conclusion, e.g. `(hUV : Set.MapsTo g U V)` with `V` only in the hypotheses — "it's underdetermined because `V` is a metavariable", and `fun_prop` cannot discharge `MapsTo` side goals. A variant that trades the hypothesis for a smaller set (`… (U ∩ g ⁻¹' V)`) is fine.
- **Fix:** remove it; if the base predicate should be tagged, do it in a separate PR with Zulip buy-in. Conversely, *do* tag genuine transition lemmas such as `Meromorphic.circleIntegrable_log_norm` with `@[fun_prop]`. (PR 35564, 42570, 42475)

### 4.5 `@[pp_nodot]` on a def meant to display with dot notation — JUDGMENT
- **Fix:** `@[pp_nodot] noncomputable def posLog …`. (PR 23628)

### 4.6 Don't `@[expose]` a def; use its `_def` lemma — JUDGMENT
- **Fix:** use `herglotzRieszKernel_def`; revert unexplained `@[expose] public section` to reduce diff. (PR 32675, 36278)

### 4.7 `@[grind]` naming still follows `_of_` — JUDGMENT
- **Fix:** `re_eq_re_if_cexp_eq_cexp` → `re_eq_re_of_cexp_eq_cexp` (`_if_` → `_of_`). (PR 35640)

### 4.8 Tag the obvious attributes on your own API — SEMI
- `@[gcongr]` on every `_mono` lemma (`trunc_mono`); `attribute [gcongr] Set.Finite.subset` where a `grw` needs it (add it at the lemma itself).
- `@[grind =]` on `mem_support`-style unfolding lemmas.
- `attribute [local simp] foo_top foo_coe` right after the case-lemmas of a `WithTop`-indexed def.
- `@[to_fun (attr := simp)]` on trivial evaluation lemmas such as `meromorphicOrderAt_zero` so that base cases become `simp`. (PR 41809, 44629)

---

## 5. Formatting & indentation

### 5.1 Signature continuation lines indent 4 spaces — MECHANICAL
- **Detect:** a hypothesis/continuation line under `theorem`/`lemma` indented only 2 spaces.
- **Fix:** `  (hf₂ : CircleIntegrable f₂ c R) :` → `    (hf₂ : CircleIntegrable f₂ c R) :`. (PR 31556, 31581, 31583 — flagged 10+ times)

### 5.2 `calc`: following lines indent +2; justifications indent further — MECHANICAL
```
calc proximity (f₁ + f₂) ⊤ r + …
  _ ≤ (proximity f₁ ⊤ r + …) := by
    …
```
"The lines following a `calc` should be indented by two spaces … it fits with Lean's general rule of 'indent blocked code'." (PR 33704, 31556, 31581)

### 5.3 Don't split code fragments across lines in docstrings — MECHANICAL
- **Detect:** an inline `` `f₁ + f₂` `` broken over a line wrap. Keep it intact; rewrap surrounding prose. (PR 31262)

### 5.4 Spacing hygiene — MECHANICAL
- `¬MeromorphicAt` → `¬ MeromorphicAt`; `hf: T` → `hf : T`; `h₂a,circleMap` → `h₂a, circleMap`; `[ mul_pos … ]` → `[mul_pos …]`. (PR 38581, 36278, 35399)

### 5.5 No blank lines between struct fields; one blank line before a top-level lemma — MECHANICAL
- "We generally don't insert blank lines between fields of a structure." (PR 40191, 36673)

### 5.6 Leading-dot `|>.` continuation for long chains — MECHANICAL
- `… hw).differentiableAt.differentiableWithinAt` → break with `…\n    |>.differentiableAt.differentiableWithinAt`. (PR 41952, 40696)

---

## 6. Documentation & docstrings

### 6.1 Fix typos — MECHANICAL
- Flagged: "non-trival", "Titerated", "supporty", "on will", "analytin", "it collect" → "it collects". (PR 38581, 36214, 40957, 36264, 40191, 42020)

### 6.2 Common nouns lowercase in prose — MECHANICAL
- "Complex Analysis" → "complex analysis." (PR 31583)

### 6.3 Italics for defined terms; backticks only for code — JUDGMENT (light)
- `` `Canonical Decomposition` `` → *Canonical Decomposition*. (PR 36264)

### 6.4 Disambiguate `Finset.sum` in docstrings — MECHANICAL
- `∑ a, f a` → `∑ a ∈ s, f a`. (PR 31581)

### 6.5 Docstring must describe the actual statement/concept — JUDGMENT
- "counting" → "characteristic" where the function is `characteristic`; "Derivatives" → "Iterated derivatives" for iterated lemmas. (PR 31053, 36597, 32385, 38984, 37477)

### 6.6 Explain constants/non-obvious conditions — JUDGMENT
- State that `log 2` comes from two summands / `log s.card` for `s.card` summands; explain "no poles" = `MeromorphicNFOn g ∧ g ≠ 0`. (PR 31556, 33704, 37477, 40696)

### 6.7 Add cross-references between related theorems — JUDGMENT
- "See `MeromorphicOn.circleAverage_log_norm` for Jensen's formula in the original context" (+ the reverse link). (PR 31583)

### 6.8 Docstring variable names must match the definition — MECHANICAL
- Docstring `g` vs definition `h` — pick one. Also hypothesis names: docstring says `g` while the binder is `f`. (PR 40191, 41817)

### 6.9 Outline long proofs with comments — JUDGMENT
- Add step comments to giant `rw`/many-step proofs. (PR 40191, 37477)

### 6.10 Document literature errors / counterexamples in module docs — JUDGMENT
- A hypothesis that silently fixes a mistake in the literature: document the error + counterexample. "it may not be documented anywhere else at all!" (PR 30494)

### 6.11 Cite the bibliography file, don't inline references — JUDGMENT (PR 38581)

### 6.12 Delete now-pointless "deviating from naming convention" docstrings after a rename — SEMI (PR 36214)

---

## 7. API / design

### 7.1 Unfolding an instance/def in `rw` means a missing/misused API lemma — JUDGMENT/SEMI
- **Detect:** `rw [instPosPart, …]`, `unfold Foo`, `simp [Foo]` where `Foo` is a def.
- **Fix:** add/use the proper lemma: `rw [posPart_def]`, `rw [negPart_def]`, `rw [canonicalFactor_def]`. "`rw [instPosPart …]` suggests we're missing a lemma … Please add the lemma you need." (PR 30494, 36278)

### 7.2 Add symmetric / turned-around variants — JUDGMENT
- Add the `+`-symmetric and the `g`-hypothesis variant; `Meromorphic.congr_codiscrete` + `meromorphic_congr_codiscrete` alongside the `On` version. Also: an `↔` version "for good measure" once both directions are available; a `codiscrete` version (no set `U`, no `IsOpen U`) beside each `codiscreteWithin U` lemma; the two-parameter form of an idempotence lemma (`(D.trunc y₁).trunc y₂ = D.trunc (min y₁ y₂)`). (PR 31262, 34302, 43888, 41684, 41809)

### 7.3 Add `sub`/`sum`/`^ℕ` companions to `add`/`^ℤ` — JUDGMENT
- Add `circleAverage_fun_sub`, `circleAverage_fun_sum`; add the `n : ℕ` power version. For a `*` lemma, also the `Finset.prod` and `finprod` versions: "Why only those two and not the `Finset.prod` or `finprod` versions?" (PR 31556, 35689, 34919, 41684)

### 7.4 Add the genuinely missing base lemma instead of working around it — JUDGMENT
- A proof "working too hard" that duplicates something provable from a `Pi.*`/`WithTop.*`/`Function.*` lemma that doesn't yet exist: add the base lemma (`coe_single`, `Pi.single_pos`, `WithTop.untop₀_one`, `conj_circleMap`, a `positivity` extension, `@[fun_prop] Measurable.posPart/negPart`). When a proof deviates from the paper proof, ask why — usually "missing API" (add it) or "missing automation" (tag `@[simp]`). (PR 34919, 37477, 40664, 36938, 38500, 41496)

### 7.5 Generalize instead of special-casing — JUDGMENT
- `single x` with an arbitrary value `n`, not fixed `1`; Liouville over a finite-dim inner product space, not `ℝ`; prove the general lemma first, then derive the special case. Further instances: center `0` → arbitrary `c` ("This and the previous lemma are specialized to `0` in a way that most others are not"); exponent `-2` → any `n : ℤ`, and then try to drop `n < 0` too; truncation at `1` → at any `k`; `circleIntegrable_log_norm_sub_const` → the simpler `circleIntegrable_log_norm`, or `Meromorphic f → CircleIntegrable (log ‖f ·‖) c r` without `0 ≤ r`. (PR 34919, 35640, 40664, 40533, 32385, 38581, 42475, 41817, 41809)

### 7.6 Follow existing design patterns (`Finsupp.single`, `Pi.single`) — JUDGMENT
- Use `Classical.decEq` in the definition but take a `Decidable` argument in the expansion lemma (`single_apply`), mirroring `Finsupp.single`. (PR 34919)

### 7.7 Use dot notation wherever possible — SEMI
- `Function.Even.add proximity_even logCounting_even` → `proximity_even.add logCounting_even`; `Function.Even (characteristic f a)` → `(characteristic f a).Even`. Missing dot notation often signals a namespacing error. (PR 33889, 36938, 36278, 37477)

### 7.8 Prefer `/` over `* ⁻¹` — JUDGMENT
- `(z - w)⁻¹ • …` → `((z - c) / (z - w)) • …`. "here and throughout, I think we would normally write it this way." (PR 34482, 41817)

### 7.9 Add `sub` versions of lemmas rather than `by rfl` sub↔add casts — JUDGMENT
- Repeated `(by rfl : (f · - a) = f + (fun _ ↦ -a))`: add `…_sub_…` variants instead. (PR 38581, 40533)

### 7.10 Right `private` calibration — JUDGMENT
- Unmark `private` on reasonable public statements (and then fix their name/namespace, possibly moving them to a better file: `mulSupport_pow_subset_support` → public `mulSupport_zpow_subset_support`); mark genuinely odd helpers `private` (and then don't use `aux`). A docstring that begins "Helper lemma for …" signals `private`. "aside from the name, I don't see any reason this should be `private`." (PR 38500, 36264, 35399, 42475, 41817)

### 7.11 Prefer a `structure` (+ dot notation) for compound concepts; make it `Prop` — JUDGMENT
- `∃ g, P ∧ Q ∧ R` → `structure CanonicalDecomp … : Prop where …`; `: Prop` avoids a universe bump. (PR 37477, 40191)

### 7.12 Reuse existing library lemmas instead of reproving — SEMI
- `Set.Subsingleton.eq_empty_or_singleton`; `Pi.support_single_of_ne`; `Integrable.pos_part`; `Function.Even.const`; `WithTop.untop₀_natCast`. (PR 36597, 34919, 38500, 40664, 40957)

### 7.13 Use the existing def instead of its unfolding — JUDGMENT
- **Detect:** statements built from a composite that already has a name, e.g. `Complex.re ∘ herglotzRieszKernel c w` while `poissonKernel c w` exists (`poissonKernel_eq_re_herglotzRieszKernel`); hand-rolled minimum gaps where `Set.infsep` exists.
- **Fix:** state with the named def. "I'm very confused why everything in this file is stated in terms of `re ∘ herglotzRieszKernel` instead of `poissonKernel`." (PR 42475, 42020)

### 7.14 Hypotheses no stronger than the proof needs — JUDGMENT
- **Detect:** a hypothesis `∀ j, P j` when only `j ≤ d` is used; side conditions (`0 ≤ r`, `n < 0`, `w ≠ 0`) that the proof never really uses.
- **Fix:** weaken: `(ha : ∀ j ≤ d, MeromorphicOn (a j) U)`. (PR 44629, 41817, 42475)

### 7.15 Factor reusable lemmas out of long proofs; drop esoteric one-offs — JUDGMENT
- **Detect:** a proof with many `have`s that prove general facts about the ambient objects (`negPart_divisor_sum_le`, `negPart_divisor_mul_le`, `Finset.Nontrivial.two_le_card`, a degree-zero Liouville `isConst_of_isBigO_one`); private helpers about `WithTop ℤ` arithmetic that exist only to push one proof through.
- **Fix:** state the general lemmas next to their siblings in the right file, prove the theorem from them, and delete the specialised helpers ("Seems a bit esoteric, and with the approach I just documented, also not necessary"). Sometimes this reverses the order: prove the other theorem first and derive this one "backwards". "There's lot of room to simplify the arguments here and factor out lemmas." (PR 44629, 42020, 43888)

### 7.16 Build defs from generic combinators; `abbrev` specialisations get no duplicate API — JUDGMENT
- **Detect:** a bespoke `def` that is really `mapRange`/`comp` with a fixed function; an `abbrev` specialisation (`truncate₁ := truncate 1 _`) followed by a copy of the whole API (`_apply`, `_zero`, `_le`, `_nonneg` …).
- **Fix:** define via the combinator (`D.mapRange (min · y) (min_eq_left hy)`) and add its missing generic lemmas (`support_mapRange_subset`); keep the `abbrev` but delete the copied lemmas, since `D.truncate_le 1 _` already works ("Lean can read it from the expected type") and `simp` proves the `_apply` lemmas. (PR 41809)

### 7.17 State eventual facts with `∀ᶠ`, matching neighbouring lemmas — JUDGMENT
- **Detect:** `{x | f x ≠ 0} ∈ codiscreteWithin U`.
- **Fix:** `∀ᶠ x in codiscreteWithin U, f x ≠ 0`, named `eventually_codiscreteWithin_apply_ne_zero`; if the set form is really needed, use the simp-normal `(f ⁻¹' {0})ᶜ`. (PR 41684)

### 7.18 Put a lemma where it minimises imports — JUDGMENT
- **Fix:** "If you move this into `FirstMainTheorem`, you can drop the `…LogCounting.Truncated` import." Check each import of a new file: is it needed by more than one lemma that could live elsewhere? (PR 46608)

---

## 8. Notation & scoping / `open`

### 8.1 Keep notation scoped — JUDGMENT
- `notation "log⁺" => posLog` → `scoped notation …`, scoped to `Real`. (PR 23628)

### 8.2 Open the scope a tactic needs — SEMI
- `open scoped ComplexOrder in` for `positivity` on ℂ; `open scoped Pointwise` for `+ᵥ`/`- {c}`. (PR 36264, 40533)

### 8.3 `open … in` to strip namespace clutter; reuse already-open namespaces — SEMI
- `open Finset in` / `open Complex in`; drop explicit `volume` (`MeasureTheory` already open). (PR 36597, 36938, 35640)

---

## 9. PR process / meta (report as advice; never auto-edit)

### 9.1 Separate renames (with deprecations) from feature PRs — JUDGMENT
- Name new lemmas correctly here; move pre-existing renames + `@[deprecated]` aliases into a dedicated PR (use `scripts/`; keep the diff minimal). "As it stands, we have the worst of both worlds." (PR 31581)

### 9.2 Don't open a fresh PR when one goes sideways — JUDGMENT
- Keep working in the same PR to preserve comment history. (PR 32311)

### 9.3 Take design decisions to Zulip — JUDGMENT
- New core predicate, tagging a predicate family `fun_prop`, `⁻¹` vs negative power, generalizations: open/point to a Zulip thread first. (PR 30494, 31581, 35564, 41817)

### 9.4 Minimize the diff / split code movement — JUDGMENT
- Revert unrelated changes (`@[expose] public section`, `open` reordering, re-wrapping or reformatting existing docstrings without changing their meaning: "I do wonder why there was so much churn in the docstrings … That adds a lot to the diff for essentially no benefit"); split pure code movement into its own PR. (PR 24845, 32675, 41303)

### 9.5 Split large auxiliary API into its own PR — JUDGMENT (PR 38500, 35564)

### 9.6 Deprecation dates are the real date — SEMI
- **Detect:** `@[deprecated … (since := "YYYY-MM-DD")]` dated before the PR's latest revision.
- **Fix:** set `since` to today's date before (re)requesting review: "please update the deprecation dates." (PR 42475)

---

## Auto-fix priority (highest-value, lowest-risk first)

1. **MECHANICAL formatting/prose:** 5.1 signature indent · 5.2 calc indent · 5.4 spacing · 5.5 struct blank lines · 5.3 docstring code splits · 6.1 typos · 6.2 lowercase · 6.4 `∑ a ∈ s` · 6.8 doc var names · 3.18 `conv_rhs`.
2. **SEMI tactic rewrites (compile-check each):** 3.4 `simpa … using` · 3.21a `cases a <;>` · 3.8 terminal `exact` · 3.11 `by_cases!` · 3.12 `eq_or_ne` · 3.23 `obtain rfl` · 3.24 `ring`/`mod_cast` · 3.25 no `show` in `rw` · 3.26 `congr! with` · 3.33 inline single-use rewrite `have`s · 3.28 merge `filter_upwards` · 3.30 `#s` · 3.15 `positivity` · 3.1 `gcongr` · 3.13 un-squeeze · 2.1 omit `∈ univ` · 2.2 `⊤`→`Set.univ` · 4.1 `protected` · 4.8 `@[gcongr]` on `_mono` · 9.6 deprecation dates.
3. **JUDGMENT (propose, don't auto-apply):** all of §1.5–1.24 semantic naming · §2.3 `Meromorphic` predicate · §3.32 data by tactics · §4.2/4.4 attribute appropriateness · §7 API/design · every other §9 process rule.
