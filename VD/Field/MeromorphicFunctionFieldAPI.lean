/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import VD.MathlibSubmitted.FunctionFieldRepresentatives
public import VD.MathlibSubmitted.MeromorphicGermZero

/-!
# Order and Divisor on the Field of Meromorphic Functions

This file defines order and divisor for elements of the ring `MeromorphicOn.functionRing 𝕜 𝕜' U` of
meromorphic functions modulo equality along `codiscreteWithin U`:

- `MeromorphicOn.FunctionRing.orderAt`: the order at a point of `U`, additive on products;
- `MeromorphicOn.FunctionRing.divisor`: the divisor, additive on products of nonzero elements.

The definitions use the representative chosen by `MeromorphicOn.FunctionRing.out`; the accompanying
lemmas `orderAt_coe` and `divisor_coe` show independence of that choice on preperfect sets.
-/

@[expose] public section

/-
# Upstreaming notes

This material follows `VD/Field/FunctionFieldRepresentatives.lean` upstream, as a separate PR. It
waits for two open Mathlib PRs (state 2026-12-17):
- #45423 (`VD/MathlibSubmitted/MeromorphicGermZero.lean`) provides the input for `coe_eq_zero_iff`,
  and hence for `eq_zero_iff_forall_orderAt_eq_top`, `orderAt_ne_top` and `divisor_mul`.
- #46640 renames `meromorphicOrderAt_add` to `le_meromorphicOrderAt_add` and reverses
  `meromorphicOrderAt_neg`. Once it is merged, the proofs of `min_orderAt_le_orderAt_add` and
  `orderAt_neg` change, and `min_orderAt_le_orderAt_add` should become `le_orderAt_add`.
-/

open Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝕜' : Type*} [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {U : Set 𝕜} {f : 𝕜 → 𝕜'} {x : 𝕜}

namespace MeromorphicOn.FunctionRing

/-!
## Order at a Point
-/

/-- The order of an element of `functionRing 𝕜 𝕜' U` at a point, defined as the order of the
chosen representative. On preperfect sets, this is the order of any representative, see
`MeromorphicOn.FunctionRing.orderAt_coe`. -/
noncomputable def orderAt (a : functionRing 𝕜 𝕜' U) (x : 𝕜) : WithTop ℤ :=
  meromorphicOrderAt (out a) x

/-- On preperfect sets, the order of an element at a point of `U` equals the order of any
meromorphic representative. -/
theorem orderAt_coe (hU : Preperfect U) (hf : MeromorphicOn f U) (hx : x ∈ U)
    {a : functionRing 𝕜 𝕜' U} (hfa : (f : Germ (codiscreteWithin U) 𝕜') = a) :
    orderAt a x = meromorphicOrderAt f x :=
  (meromorphicOrderAt_congr
    ((hf x hx).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (meromorphicOn_out a x hx) hx hU (out_eventuallyEq hfa).symm)).symm

/-- The order at points of a preperfect set is additive on products. -/
theorem orderAt_mul (hU : Preperfect U) (hx : x ∈ U) (a b : functionRing 𝕜 𝕜' U) :
    orderAt (a * b) x = orderAt a x + orderAt b x := by
  rw [orderAt_coe hU ((meromorphicOn_out a).mul (meromorphicOn_out b)) hx
    (by push_cast [coe_out]; rfl)]
  exact meromorphicOrderAt_mul (meromorphicOn_out a x hx) (meromorphicOn_out b x hx)

/--
The germ of a function meromorphic on a preperfect set `U` vanishes iff the function has infinite
order at every point of `U`.
-/
theorem coe_eq_zero_iff (hf : MeromorphicOn f U) (hU : Preperfect U) :
    (f : Germ (codiscreteWithin U) 𝕜') = 0 ↔ ∀ x ∈ U, meromorphicOrderAt f x = ⊤ := by
  rw [show (0 : Germ (codiscreteWithin U) 𝕜') = ((0 : 𝕜 → 𝕜') : Germ _ 𝕜') from rfl, Germ.coe_eq]
  exact hf.eventuallyEq_zero_codiscreteWithin_iff_forall_meromorphicOrderAt_eq_top hU

/-- On a preperfect set, an element vanishes iff its order is infinite at every point of `U`. -/
theorem eq_zero_iff_forall_orderAt_eq_top (hU : Preperfect U) {a : functionRing 𝕜 𝕜' U} :
    a = 0 ↔ ∀ x ∈ U, orderAt a x = ⊤ := by
  rw [Subtype.ext_iff, ← coe_out a]
  exact coe_eq_zero_iff (meromorphicOn_out a) hU

/-- On a preconnected set with at least two points, nonzero elements have finite order at every
point of `U`. In particular, `orderAt · x` restricts to a `ℤ`-valued valuation on the field of
meromorphic functions. -/
theorem orderAt_ne_top (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) {a : functionRing 𝕜 𝕜' U}
    (ha : a ≠ 0) (hx : x ∈ U) : orderAt a x ≠ ⊤ := by
  have hU := h₁U.preperfect_of_nontrivial h₂U
  have h : ¬∀ y ∈ U, orderAt a y = ⊤ := fun h ↦ ha ((eq_zero_iff_forall_orderAt_eq_top hU).2 h)
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  exact ((meromorphicOn_out a).exists_meromorphicOrderAt_ne_top_iff_forall_mem
    ⟨h₂U.nonempty, h₁U⟩).1 ⟨y, hy, hne⟩ x hx

/-!
### Order of Sums, Powers and Inverses

On preperfect sets, `orderAt · x` behaves like a valuation on the ring of meromorphic functions.
-/

/-- On a preperfect set, the order of an element at a point of `U` equals the order of any
meromorphic function that agrees with the chosen representative along `codiscreteWithin U`. -/
theorem orderAt_eq_of_out_eventuallyEq (hU : Preperfect U) (hx : x ∈ U) {a : functionRing 𝕜 𝕜' U}
    (hf : MeromorphicOn f U) (h : out a =ᶠ[codiscreteWithin U] f) :
    orderAt a x = meromorphicOrderAt f x :=
  orderAt_coe hU hf hx (by rw [← coe_out a]; exact (Germ.coe_eq.2 h).symm)

theorem orderAt_zero (hU : Preperfect U) (hx : x ∈ U) :
    orderAt (0 : functionRing 𝕜 𝕜' U) x = ⊤ := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx (fun z _ ↦ MeromorphicAt.const 0 z) out_zero]
  exact meromorphicOrderAt_eq_top_iff.2 (by simp)

theorem orderAt_one (hU : Preperfect U) (hx : x ∈ U) :
    orderAt (1 : functionRing 𝕜 𝕜' U) x = 0 := by
  classical
  rw [orderAt_eq_of_out_eventuallyEq hU hx (fun z _ ↦ MeromorphicAt.const 1 z) out_one]
  simpa using meromorphicOrderAt_const x (1 : 𝕜')

theorem orderAt_neg (hU : Preperfect U) (hx : x ∈ U) (a : functionRing 𝕜 𝕜' U) :
    orderAt (-a) x = orderAt a x := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx (meromorphicOn_out a).neg (out_neg a)]
  exact meromorphicOrderAt_neg.symm

theorem orderAt_pow (hU : Preperfect U) (hx : x ∈ U) (a : functionRing 𝕜 𝕜' U) (n : ℕ) :
    orderAt (a ^ n) x = n * orderAt a x := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx ((meromorphicOn_out a).pow n) (out_pow a n)]
  exact meromorphicOrderAt_pow (meromorphicOn_out a x hx)

theorem orderAt_inv (hU : Preperfect U) (hx : x ∈ U) (a : functionRing 𝕜 𝕜' U) :
    orderAt a⁻¹ x = -orderAt a x := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx (meromorphicOn_out a).inv (out_inv a)]
  exact meromorphicOrderAt_inv

theorem min_orderAt_le_orderAt_add (hU : Preperfect U) (hx : x ∈ U) (a b : functionRing 𝕜 𝕜' U) :
    min (orderAt a x) (orderAt b x) ≤ orderAt (a + b) x := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx ((meromorphicOn_out a).add (meromorphicOn_out b))
    (out_add a b)]
  exact meromorphicOrderAt_add (meromorphicOn_out a x hx) (meromorphicOn_out b x hx)

/-- If `a` has strictly smaller order than `b` at `x`, then `a + b` has the order of `a`. -/
theorem orderAt_add_eq_left_of_lt (hU : Preperfect U) (hx : x ∈ U) {a b : functionRing 𝕜 𝕜' U}
    (h : orderAt a x < orderAt b x) : orderAt (a + b) x = orderAt a x := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx ((meromorphicOn_out a).add (meromorphicOn_out b))
    (out_add a b)]
  exact meromorphicOrderAt_add_eq_left_of_lt (meromorphicOn_out b x hx) h

/-- The order of a finite sum is at least the minimum of the orders of the summands. -/
theorem le_orderAt_sum (hU : Preperfect U) (hx : x ∈ U) {ι : Type*} {s : Finset ι}
    {c : ι → functionRing 𝕜 𝕜' U} {n : WithTop ℤ} (h : ∀ i ∈ s, n ≤ orderAt (c i) x) :
    n ≤ orderAt (∑ i ∈ s, c i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, orderAt_zero hU hx]
    exact le_top
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (le_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))) (min_orderAt_le_orderAt_add hU hx _ _)

/-!
## The Divisor
-/

/-- The divisor of an element of `functionRing 𝕜 𝕜' U`, defined as the divisor of the chosen
representative. On preperfect sets, this is the divisor of any representative, see
`MeromorphicOn.FunctionRing.divisor_coe`. -/
noncomputable def divisor (a : functionRing 𝕜 𝕜' U) : Function.locallyFinsuppWithin U ℤ :=
  MeromorphicOn.divisor (out a) U

/-- On preperfect sets, the divisor of an element equals the divisor of any meromorphic
representative. -/
theorem divisor_coe (hU : Preperfect U) (hf : MeromorphicOn f U) {a : functionRing 𝕜 𝕜' U}
    (hfa : (f : Germ (codiscreteWithin U) 𝕜') = a) :
    divisor a = MeromorphicOn.divisor f U :=
  divisor_of_eventuallyEq_codiscreteWithin_preperfect (meromorphicOn_out a) hf hU
    (out_eventuallyEq hfa)

/-- On a preconnected set with at least two points, the divisor is additive on products of
nonzero elements. In particular, it restricts to a group homomorphism on the units of the field of
meromorphic functions. -/
theorem divisor_mul (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) {a b : functionRing 𝕜 𝕜' U}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    divisor (a * b) = divisor a + divisor b := by
  have hU := h₁U.preperfect_of_nontrivial h₂U
  rw [divisor_coe hU ((meromorphicOn_out a).mul (meromorphicOn_out b))
    (by push_cast [coe_out]; rfl)]
  have hf := meromorphicOn_out a
  have hg := meromorphicOn_out b
  ext z
  by_cases hz : z ∈ U
  · lift meromorphicOrderAt (out a) z to ℤ using orderAt_ne_top h₁U h₂U ha hz with m hm
    lift meromorphicOrderAt (out b) z to ℤ using orderAt_ne_top h₁U h₂U hb hz with n hn
    simp [divisor, hf, hg, hf.mul hg, hz, meromorphicOrderAt_mul (hf z hz) (hg z hz), ← hm, ← hn,
      ← WithTop.coe_add]
  · simp [hz]

/-- On a preperfect set, the divisor of the inverse is the negative of the divisor. -/
theorem divisor_inv (hU : Preperfect U) (a : functionRing 𝕜 𝕜' U) : divisor a⁻¹ = -divisor a := by
  rw [divisor_coe hU (meromorphicOn_out a).inv (by rw [Germ.coe_inv, coe_out, coe_inv])]
  ext z
  by_cases hz : z ∈ U
  · simp [divisor, meromorphicOn_out a, (meromorphicOn_out a).inv, hz, meromorphicOrderAt_inv]
  · simp [hz]

end MeromorphicOn.FunctionRing
