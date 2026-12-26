import Mathlib

namespace FiniteEnergyPlane

open Topology TopologicalSpace

/-- Countable covers from a map into a second-countable space. Let `F : α → X` with `X`
second countable, `B ⊆ α`, and for each `s ∈ B` let `N s ⊆ α`. Suppose every `s ∈ B` has an open
`U ∋ F s` such that every `b ∈ B` with `F b ∈ U` lies in `N s`. Then some countable `S ⊆ B`
satisfies: every `b ∈ B` lies in `N s` for some `s ∈ S`. -/
theorem exists_countable_subset_forall_mem_of_secondCountable {α X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (F : α → X) (B : Set α) (N : α → Set α)
    (hN : ∀ s ∈ B, ∃ U : Set X, IsOpen U ∧ F s ∈ U ∧ ∀ b ∈ B, F b ∈ U → b ∈ N s) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, b ∈ N s := by
  sorry

end FiniteEnergyPlane
