import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace FiniteEnergyPlane

open MeasureTheory
open scoped BoundedContinuousFunction

/-- Continuous representative of `W^{2,4}_T` jets: there is a continuous linear map `U` from
`diskW2p e c₀` to bounded continuous functions `ℂ → V 1 × (ℂ [×1]→L[ℝ] V 1)` such that, for every
`x`, `U x = (x.1, x.2.1)` almost everywhere on the open unit disk. -/
theorem exists_clm_boundedContinuous_rep_diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × (ℂ [×1]→L[ℝ] V 1)), ∀ x : diskW2p e c₀,
      ∀ᵐ z ∂diskMeasure, U x z = ((x : DiskJet2).1 z, (x : DiskJet2).2.1 z) := by
  sorry

end FiniteEnergyPlane
