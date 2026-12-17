/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Meromorphic.FunctionField
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Representatives for Elements of the Function Field

Every element of the ring `MeromorphicOn.functionRing 𝕜 𝕜' U` of meromorphic functions modulo
equality along `codiscreteWithin U` is represented by a function meromorphic on `U`. This file
provides two ways to choose a representative.

- `MeromorphicOn.FunctionRing.out` is an arbitrary choice, compatible with the algebraic operations
  along `codiscreteWithin U`.
- `MeromorphicOn.FunctionRing.toNF` is a representative in normal form. If `U` is preperfect, its
  values on `U` do not depend on any choice.

In the opposite direction, `MeromorphicOn.toFunctionRing` and `Meromorphic.toFunctionRing` map a
meromorphic function to the element that it represents. The constants are embedded by
`MeromorphicOn.FunctionRing.constAlgHom`.

For `U = univ`, the file provides the `Fact` instances that make `functionRing 𝕜 𝕜' univ` a field
whenever `𝕜` is preconnected.
-/

@[expose] public section

/-
# Upstreaming plan

Project context: this file continues `Mathlib/Analysis/Meromorphic/FunctionField.lean`, which was
merged as PR #46392 on 2026-12-17. Its consumers are `VD/Field/MeromorphicFunctionFieldAPI.lean`
(order and divisor) and the files `FunctionRingCharacteristic.lean`, `GrowthField.lean` and
`RationalCharacteristic.lean` in `VD/AlgebraicDependence/`.

Status: ready for submission as one PR that touches one Mathlib file. The material depends on
Mathlib master only. It was checked against the Mathlib revision pinned in `lake-manifest.json`
(`e445949d`, 2026-12-17). On that day, no open Mathlib PR touched the target file. The draft PR
#39826 (wwylele, `please-adopt`) constructs the same field as a quotient type and has its own
versions of `out` and `toNF`.

## Step 1: extend `Mathlib/Analysis/Meromorphic/FunctionField.lean`

- Replace the import of `Mathlib.Analysis.Meromorphic.Order` by

      public import Mathlib.Analysis.Meromorphic.IsolatedZeros
      public import Mathlib.Analysis.Meromorphic.NormalForm

  No other Mathlib file imports the target file, so the longer import list affects nothing else.
- In the `variable` block, replace `{f : 𝕜 → 𝕜'}` by `{f g : 𝕜 → 𝕜'}`.
- Delete the last line `end MeromorphicOn` of the target file. In its place, insert everything that
  follows the line `namespace MeromorphicOn` of this file. The namespace is still open there.
- Append the following paragraphs to the module docstring.

      Every element of `MeromorphicOn.functionRing 𝕜 𝕜' U` is represented by a function meromorphic
      on `U`. The file provides two ways to choose a representative.

      - `MeromorphicOn.FunctionRing.out` is an arbitrary choice, compatible with the algebraic
        operations along `codiscreteWithin U`.
      - `MeromorphicOn.FunctionRing.toNF` is a representative in normal form. If `U` is preperfect,
        its values on `U` do not depend on any choice.

      In the opposite direction, `MeromorphicOn.toFunctionRing` and `Meromorphic.toFunctionRing` map
      a meromorphic function to the element that it represents.

Why this location. The target file is short (under 300 lines), and the material is the basic API of
the type defined there. If reviewers object to the heavier imports, the section "The Normal Form
Representative" can move to a file of its own. Without that section, the import of
`Mathlib.Analysis.Meromorphic.Order` suffices.

Points that reviewers might raise:
- The lemmas `out_add`, `out_mul`, … state equality along a filter, but are not named
  `out_add_eventuallyEq`. This follows `MeasureTheory.AEEqFun.coeFn_add` and
  `MeasureTheory.Lp.coeFn_add`.
- `constAlgHom` is not an instance `Algebra 𝕜' (functionRing 𝕜 𝕜' U)`. For `𝕜' = 𝕜`, such an
  instance would compete with the algebra structure that `functionRing` has as a subalgebra.

## PR title and description (draft)

feat(Analysis/Meromorphic): representatives for elements of the field of meromorphic functions

Provide basic API for the ring `MeromorphicOn.functionRing 𝕜 𝕜' U` of meromorphic functions modulo
equality along `codiscreteWithin U`, which was introduced in #46392.

- `MeromorphicOn.toFunctionRing` and `Meromorphic.toFunctionRing` map a meromorphic function to the
  element that it represents.
- `MeromorphicOn.FunctionRing.out` chooses a meromorphic representative. The lemmas `out_add`,
  `out_mul`, `out_inv`, … show that the choice is compatible with the algebraic operations along
  `codiscreteWithin U`.
- `MeromorphicOn.FunctionRing.constAlgHom` is the embedding of the constants `𝕜'`.
- `MeromorphicOn.FunctionRing.toNF` is a representative in normal form. On preperfect sets, it is
  unique up to values outside of `U`.
- Two `Fact` instances make `functionRing 𝕜 𝕜' univ` a field if `𝕜` is preconnected, for instance if
  `𝕜` is `ℝ` or `ℂ`.

Order and divisor of elements of the function ring will follow in a later PR, which depends on
#45423.

This material is used in [Project VD](https://github.com/kebekus/ProjectVD), formalizing Value
Distribution Theory for meromorphic functions on the complex plane. Claude Code was used to create
this PR.

## Step 2: after the merge

- Delete this file and remove `VD.Field.FunctionFieldRepresentatives` from `VD.lean`.
- In `VD/Field/MeromorphicFunctionFieldAPI.lean`, replace the import of this file by
  `Mathlib.Analysis.Meromorphic.FunctionField`.

## Where the material ends up

All declarations are public and go to `Mathlib/Analysis/Meromorphic/FunctionField.lean`.
-/

open Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝕜' : Type*} [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {U : Set 𝕜} {f g : 𝕜 → 𝕜'}

namespace MeromorphicOn

/-!
## The Element Represented by a Meromorphic Function
-/

/-- The element of `functionRing 𝕜 𝕜' U` represented by a function meromorphic on `U`. See
`MeromorphicOn.toFunctionRingAlgHom` for the bundled version, as an algebra homomorphism. -/
def toFunctionRing (hf : MeromorphicOn f U) : functionRing 𝕜 𝕜' U :=
  ⟨(f : Germ (codiscreteWithin U) 𝕜'), coe_mem_functionRing hf⟩

@[simp]
theorem coe_toFunctionRing (hf : MeromorphicOn f U) :
    (hf.toFunctionRing : Germ (codiscreteWithin U) 𝕜') = f := rfl

/-- Two meromorphic functions represent the same element of `functionRing 𝕜 𝕜' U` iff they agree
along `codiscreteWithin U`. -/
theorem toFunctionRing_eq_iff (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    hf.toFunctionRing = hg.toFunctionRing ↔ f =ᶠ[codiscreteWithin U] g :=
  Subtype.ext_iff.trans Germ.coe_eq

namespace FunctionRing

/-!
### Choice of Representatives

Every element of `functionRing 𝕜 𝕜' U` has a representative that is meromorphic on `U`. The
function `MeromorphicOn.FunctionRing.out` chooses one. The choice is compatible with the algebraic
operations along `codiscreteWithin U`: the chosen representative of a sum agrees with the sum of the
chosen representatives, and similarly for products, powers, inverses and quotients.
-/

/-- A choice of meromorphic representative of an element of `functionRing 𝕜 𝕜' U`. -/
noncomputable def out (a : functionRing 𝕜 𝕜' U) : 𝕜 → 𝕜' :=
  (mem_functionRing_iff.1 a.property).choose

/-- The chosen representative is meromorphic on `U`. -/
theorem meromorphicOn_out (a : functionRing 𝕜 𝕜' U) : MeromorphicOn (out a) U :=
  (mem_functionRing_iff.1 a.property).choose_spec.1

@[simp]
theorem coe_out (a : functionRing 𝕜 𝕜' U) :
    ((out a : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜') = a :=
  (mem_functionRing_iff.1 a.property).choose_spec.2

/-- Any representative of an element agrees with the chosen one along `codiscreteWithin U`. -/
theorem out_eventuallyEq {a : functionRing 𝕜 𝕜' U}
    (hfa : (f : Germ (codiscreteWithin U) 𝕜') = a) : out a =ᶠ[codiscreteWithin U] f :=
  Germ.coe_eq.1 (by rw [hfa, coe_out])

/-- The chosen representative of the element represented by `f` agrees with `f` along
`codiscreteWithin U`. -/
theorem out_toFunctionRing (hf : MeromorphicOn f U) :
    out hf.toFunctionRing =ᶠ[codiscreteWithin U] f := out_eventuallyEq rfl

/-- The chosen representative of an element is zero along `codiscreteWithin U` iff the element
vanishes. -/
theorem out_eventuallyEq_zero_iff {a : functionRing 𝕜 𝕜' U} :
    out a =ᶠ[codiscreteWithin U] 0 ↔ a = 0 := by
  rw [← Germ.coe_eq, coe_out, Germ.coe_zero, ZeroMemClass.coe_eq_zero]

theorem out_zero : out (0 : functionRing 𝕜 𝕜' U) =ᶠ[codiscreteWithin U] 0 :=
  out_eventuallyEq rfl

theorem out_one : out (1 : functionRing 𝕜 𝕜' U) =ᶠ[codiscreteWithin U] 1 :=
  out_eventuallyEq rfl

theorem out_add (a b : functionRing 𝕜 𝕜' U) : out (a + b) =ᶠ[codiscreteWithin U] out a + out b :=
  out_eventuallyEq (by simp)

theorem out_neg (a : functionRing 𝕜 𝕜' U) : out (-a) =ᶠ[codiscreteWithin U] -out a :=
  out_eventuallyEq (by simp)

theorem out_sub (a b : functionRing 𝕜 𝕜' U) : out (a - b) =ᶠ[codiscreteWithin U] out a - out b :=
  out_eventuallyEq (by simp)

theorem out_mul (a b : functionRing 𝕜 𝕜' U) : out (a * b) =ᶠ[codiscreteWithin U] out a * out b :=
  out_eventuallyEq (by simp)

theorem out_inv (a : functionRing 𝕜 𝕜' U) : out a⁻¹ =ᶠ[codiscreteWithin U] (out a)⁻¹ :=
  out_eventuallyEq (by simp)

theorem out_div (a b : functionRing 𝕜 𝕜' U) : out (a / b) =ᶠ[codiscreteWithin U] out a / out b :=
  out_eventuallyEq (by simp)

theorem out_pow (a : functionRing 𝕜 𝕜' U) (n : ℕ) : out (a ^ n) =ᶠ[codiscreteWithin U] out a ^ n :=
  out_eventuallyEq (by simp)

theorem out_zpow (a : functionRing 𝕜 𝕜' U) (n : ℤ) : out (a ^ n) =ᶠ[codiscreteWithin U] out a ^ n :=
  out_eventuallyEq (by simp)

theorem out_sum {ι : Type*} (s : Finset ι) (c : ι → functionRing 𝕜 𝕜' U) :
    out (∑ i ∈ s, c i) =ᶠ[codiscreteWithin U] ∑ i ∈ s, out (c i) :=
  out_eventuallyEq ((map_sum (Germ.coeRingHom _) _ s).trans (by simp))

/-!
### The Embedding of Constants
-/

variable (𝕜 𝕜' U) in
/-- The algebra homomorphism mapping a constant to the element represented by the corresponding
constant function. -/
def constAlgHom : 𝕜' →ₐ[𝕜] functionRing 𝕜 𝕜' U :=
  ((Germ.coeAlgHom 𝕜 _).comp (Pi.constAlgHom 𝕜 𝕜 𝕜')).codRestrict _
    fun c ↦ coe_mem_functionRing (const c)

@[simp]
theorem coe_constAlgHom (c : 𝕜') :
    (constAlgHom 𝕜 𝕜' U c : Germ (codiscreteWithin U) 𝕜') =
      ((fun _ ↦ c : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜') := rfl

/-- If `codiscreteWithin U` is nontrivial, the embedding of constants is injective. -/
theorem constAlgHom_injective (h : (codiscreteWithin U).NeBot) :
    Function.Injective (constAlgHom 𝕜 𝕜' U) :=
  fun _ _ hcd ↦ Germ.const_inj.1 (congrArg Subtype.val hcd)

/-- The chosen representative of a constant is the constant function along `codiscreteWithin U`. -/
theorem out_constAlgHom (c : 𝕜') :
    out (constAlgHom 𝕜 𝕜' U c) =ᶠ[codiscreteWithin U] fun _ ↦ c := out_eventuallyEq rfl

/-- The chosen representative of a scalar is the constant function along `codiscreteWithin U`. -/
theorem out_algebraMap (c : 𝕜) :
    out (algebraMap 𝕜 (functionRing 𝕜 𝕜' U) c) =ᶠ[codiscreteWithin U] fun _ ↦ algebraMap 𝕜 𝕜' c :=
  out_eventuallyEq rfl

/-!
### The Normal Form Representative
-/

/-- The canonical representative of an element of `functionRing 𝕜 𝕜' U`: the normal form of the
chosen representative. On preperfect sets, this is the unique representative in normal form, up to
values outside of `U`, see `MeromorphicOn.FunctionRing.eqOn_toNF`.

Since functions in normal form are not stable under addition or multiplication, `toNF` is a section
of `MeromorphicOn.toFunctionRingAlgHom` as a map of sets, not an algebra homomorphism. -/
noncomputable def toNF (a : functionRing 𝕜 𝕜' U) : 𝕜 → 𝕜' := toMeromorphicNFOn (out a) U

/-- The canonical representative is in normal form. -/
theorem meromorphicNFOn_toNF (a : functionRing 𝕜 𝕜' U) : MeromorphicNFOn (toNF a) U :=
  meromorphicNFOn_toMeromorphicNFOn (out a) U

/-- The canonical representative represents the element. -/
@[simp]
theorem coe_toNF (a : functionRing 𝕜 𝕜' U) :
    ((toNF a : 𝕜 → 𝕜') : Germ (codiscreteWithin U) 𝕜') = a := by
  rw [← coe_out a]
  exact (Germ.coe_eq.2 (toMeromorphicNFOn_eqOn_codiscrete (meromorphicOn_out a))).symm

/-- On preperfect sets, any normal-form representative of an element agrees with the canonical
representative on `U`. -/
theorem eqOn_toNF (hU : Preperfect U) {a : functionRing 𝕜 𝕜' U}
    (h₁g : MeromorphicNFOn g U) (h₂g : (g : Germ (codiscreteWithin U) 𝕜') = a) :
    EqOn g (toNF a) U := fun x hx ↦
  (((h₁g hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (meromorphicNFOn_toNF a hx)).1
    (MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (h₁g.meromorphicOn x hx) ((meromorphicNFOn_toNF a).meromorphicOn x hx) hx hU
      (Germ.coe_eq.1 (by rw [h₂g, coe_toNF])))).eq_of_nhds

end FunctionRing

end MeromorphicOn

/-!
## The Global Case

For `U = univ`, the ring `MeromorphicOn.functionRing 𝕜 𝕜' univ` is the ring of meromorphic functions
on `𝕜`, modulo equality away from a discrete set. The following instances make it a field whenever
`𝕜` is preconnected, for instance if `𝕜` is `ℝ` or `ℂ`.
-/

instance [PreconnectedSpace 𝕜] : Fact (IsPreconnected (univ : Set 𝕜)) := ⟨isPreconnected_univ⟩

instance : Fact (univ : Set 𝕜).Nontrivial := ⟨nontrivial_univ⟩

/-- The chosen representative of an element of `functionRing 𝕜 𝕜' univ` is meromorphic. -/
theorem MeromorphicOn.FunctionRing.meromorphic_out (a : functionRing 𝕜 𝕜' univ) :
    Meromorphic (out a) := meromorphicOn_univ.1 (meromorphicOn_out a)

/-- The element of `functionRing 𝕜 𝕜' univ` represented by a meromorphic function. -/
def Meromorphic.toFunctionRing (hf : Meromorphic f) : MeromorphicOn.functionRing 𝕜 𝕜' univ :=
  hf.meromorphicOn.toFunctionRing

@[simp]
theorem Meromorphic.coe_toFunctionRing (hf : Meromorphic f) :
    (hf.toFunctionRing : Germ (codiscreteWithin (univ : Set 𝕜)) 𝕜') = f := rfl
