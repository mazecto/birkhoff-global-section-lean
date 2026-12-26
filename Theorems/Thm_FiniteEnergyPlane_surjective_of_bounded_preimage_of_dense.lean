import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous linear map from a closed subspace of a Banach space onto a subspace `Y` is
surjective when every vector of a subspace `D` with `D ≤ Y ⊆ closure D` has a preimage of norm at
most `C` times its norm. -/
theorem surjective_of_bounded_preimage_of_dense {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Submodule ℝ E) (hX : IsClosed (X : Set E)) (Y : Submodule ℝ F) (T : X →L[ℝ] Y)
    (D : Submodule ℝ F) (hDY : D ≤ Y) (hYD : (Y : Set F) ⊆ closure (D : Set F)) (C : ℝ)
    (hC : ∀ y ∈ D, ∃ x : E, ∃ hx : x ∈ X, (T ⟨x, hx⟩ : F) = y ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective T := by
  sorry

end FiniteEnergyPlane
