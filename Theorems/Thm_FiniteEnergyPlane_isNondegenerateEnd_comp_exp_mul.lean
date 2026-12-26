import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u` is asymptotic to `P` at `∞`, then so is `z ↦ u (e^{2πiα} z)` for every real `α`. -/
theorem isNondegenerateEnd_comp_exp_mul {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (P : ReebOrbit H)
    (huP : IsNondegenerateEnd H u cylInf P 1) (α : ℝ) :
    IsNondegenerateEnd H (fun z => u (Complex.exp (((2 * π * α : ℝ) : ℂ) * Complex.I) * z))
      cylInf P 1 := by
  sorry

end FiniteEnergyPlane
