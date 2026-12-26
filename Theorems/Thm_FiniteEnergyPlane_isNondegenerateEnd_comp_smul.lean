import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u` is asymptotic to `P` at `∞`, then so is `z ↦ u (ρ z)` for every `ρ > 0`. -/
theorem isNondegenerateEnd_comp_smul {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (P : ReebOrbit H)
    (huP : IsNondegenerateEnd H u cylInf P 1) (ρ : ℝ) (hρ : 0 < ρ) :
    IsNondegenerateEnd H (fun z => u (ρ • z)) cylInf P 1 := by
  sorry

end FiniteEnergyPlane
