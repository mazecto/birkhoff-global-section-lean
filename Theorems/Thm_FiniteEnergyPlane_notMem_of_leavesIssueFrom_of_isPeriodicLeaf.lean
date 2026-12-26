import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- If all leaves through `W` issue from a zero `z₀`, then no closed leaf meets `W`. -/
theorem notMem_of_leavesIssueFrom_of_isPeriodicLeaf (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (σ : ℝ → ℂ)
    (T : ℝ) (he : ContDiff ℝ ∞ e) (h0 : charField e z₀ = 0) (hW : LeavesIssueFrom e z₀ W)
    (hσ : IsPeriodicLeaf e σ T) : ¬ ∃ τ, σ τ ∈ W := by
  sorry

end FiniteEnergyPlane
