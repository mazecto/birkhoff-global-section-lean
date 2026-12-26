import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Interior estimates of all orders. Let `J` be a smooth almost complex structure on an open set `O`, `K₀ ⊆ O`
compact, `C` a constant, `K` a compact subset of the open unit disk and `m ∈ ℕ`. There is a constant `M` that bounds
`‖Dᵐu‖` on `K` for every `C¹` `J`-holomorphic map `u` of the open unit disk into `K₀` with `‖Du‖ ≤ C`. -/
theorem exists_bound_iteratedFDeriv_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (C : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hKb : K ⊆ ball 0 1) (m : ℕ) :
    ∃ M : ℝ, ∀ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 1) →
      JHolomorphic.IsJHolomorphicOn J (ball 0 1) u → Set.MapsTo u (ball 0 1) K₀ →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ C) → ∀ z ∈ K, ‖iteratedFDeriv ℝ m u z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
