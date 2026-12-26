import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u : ℂ → V n` be asymptotic at `∞` to the periodic Reeb orbit `P`, in the sense of
`IsNondegenerateEnd H u cylInf P 1`. Then for every compact `K ⊆ V n` disjoint from `x(ℝ)` the
set of `z ∈ ℂ` with `proj H (u z) ∈ K` is bounded. -/
theorem isBounded_preimage_proj_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (u : ℂ → V n)
    (huP : IsNondegenerateEnd H u cylInf P 1) (K : Set (V n)) (hK : IsCompact K)
    (hKP : Disjoint K (Set.range P.x)) :
    Bornology.IsBounded ((proj H ∘ u) ⁻¹' K) := by
  sorry

end FiniteEnergyPlane
