import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

namespace FiniteEnergyPlane

open Set

/-- Let `K` be a compact set and `V, W : X → ℝ` continuous on `K` with `W > 0` on `K`. There is a
uniform bound `T` on the length of every time interval `[a, b]` during which a curve `γ` stays in
`K` while `V ∘ γ` has derivative `W ∘ γ`. -/
theorem exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {V W : X → ℝ} (hV : ContinuousOn V K)
    (hW : ContinuousOn W K) (hWpos : ∀ z ∈ K, 0 < W z) :
    ∃ T : ℝ, ∀ (γ : ℝ → X) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, γ t ∈ K) →
      (∀ t ∈ Icc a b, HasDerivAt (fun s => V (γ s)) (W (γ t)) t) → b - a ≤ T := by
  sorry

end FiniteEnergyPlane
