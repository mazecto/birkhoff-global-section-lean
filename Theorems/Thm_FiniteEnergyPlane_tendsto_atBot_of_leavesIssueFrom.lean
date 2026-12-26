import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- A leaf through a bounded region whose leaves issue from `z₀` tends to `z₀` at `-∞`. -/
theorem tendsto_atBot_of_leavesIssueFrom (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (σ : ℝ → ℂ) (τ : ℝ) (he : ContDiff ℝ ∞ e) (hW : Bornology.IsBounded W)
    (h : LeavesIssueFrom e z₀ W) (hσ : IsCharCurve e σ) (hτ : σ τ ∈ W) : Tendsto σ atBot (𝓝 z₀) := by
  sorry

end FiniteEnergyPlane
