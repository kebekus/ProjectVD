/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Perfect

/-!
# Nontriviality of the Filter `codiscreteWithin`

This file provides criteria guaranteeing that the filter `Filter.codiscreteWithin S` is not the
bottom filter: this happens whenever `S` is preperfect and nonempty, or whenever `S` is
preconnected with more than one point. (The criteria `codiscreteWithin_neBot_iff` and
`AccPt.codiscreteWithin_neBot` are in `Mathlib.Topology.DiscreteSubset`.)

Nontriviality of `codiscreteWithin S` guarantees that the germ ring
`Filter.Germ (codiscreteWithin S) 𝕜` is nontrivial.
-/

/-
UPSTREAMING INSTRUCTIONS (delete this comment when copying)

Part of the PR "field of meromorphic functions", together with `VD/Field/GermAlgebra.lean` and
`VD/Field/MeromorphicFunctionField.lean`.

This file does not become a Mathlib file. Its two lemmas go into an existing Mathlib file, as
marked below. The module docstring above is not copied. The target file needs no new import.

The two lemmas originally in block 1 of this file (`codiscreteWithin_neBot_iff` and
`AccPt.codiscreteWithin_neBot`, target `Mathlib/Topology/DiscreteSubset.lean`) were merged into
Mathlib as #47408, extracted from #46392.
-/

@[expose] public section

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-
Target: `Mathlib/Topology/Perfect.lean`

Insert directly after `IsPreconnected.preperfect_of_nontrivial`, inside `section Preperfect`. The
target file has `open Filter Set TopologicalSpace`, `open scoped Topology` and
`variable {α : Type*} [TopologicalSpace α] {C : Set α}`: the ambient type is called `α` there, so
rename `X` to `α` in the two statements. Nothing else changes.
-/

/-- The filter `codiscreteWithin S` is nontrivial if `S` is preperfect and nonempty. -/
theorem Preperfect.codiscreteWithin_neBot {S : Set X} (hS : Preperfect S) (hne : S.Nonempty) :
    (codiscreteWithin S).NeBot := by
  obtain ⟨x, hx⟩ := hne
  exact (hS x hx).codiscreteWithin_neBot hx

/--
The filter `codiscreteWithin S` is nontrivial if `S` is preconnected and has at least two points.
-/
theorem IsPreconnected.codiscreteWithin_neBot [T1Space X] {S : Set X} (hS : IsPreconnected S)
    (h2S : S.Nontrivial) : (codiscreteWithin S).NeBot :=
  (hS.preperfect_of_nontrivial h2S).codiscreteWithin_neBot h2S.nonempty
