import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of periodic Reeb orbits: if `Qₖ` are periodic Reeb orbits on a strictly star-shaped
level with `Qₖ.x 0 → p` and `Qₖ.T → T' > 0`, then there is a periodic Reeb orbit through `p` with
period `T'`. -/
theorem exists_reebOrbit_of_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ℕ → ReebOrbit H) (p : V n) (T' : ℝ) (hT' : 0 < T')
    (hp : Tendsto (fun k => (Q k).x 0) atTop (𝓝 p))
    (hT : Tendsto (fun k => (Q k).T) atTop (𝓝 T')) :
    ∃ P : ReebOrbit H, P.T = T' ∧ P.x 0 = p := by
  sorry

end FiniteEnergyPlane
