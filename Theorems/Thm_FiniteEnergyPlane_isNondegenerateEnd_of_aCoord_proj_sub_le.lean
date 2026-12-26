import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A nondegenerate end is stable under polynomially small perturbations of the symplectization
coordinates. Let `u : ℂ → V n` be asymptotic to the periodic Reeb orbit `P` at `∞` in the sense of
`IsNondegenerateEnd`, and let `f : ℂ → V n` satisfy, for some `κ > 0` and all `‖z‖ ≥ R`,
`|aCoord (f z) - aCoord (u z)| ≤ K (1 + ‖z‖)^{-κ}` and
`‖proj (f z) - proj (u z)‖ ≤ K (1 + ‖z‖)^{-κ}`. Then `f` is asymptotic to `P` at `∞` in the same
sense. -/
theorem isNondegenerateEnd_of_aCoord_proj_sub_le {n : ℕ} (H : V n → ℝ) (P : ReebOrbit H)
    (u f : ℂ → V n) (huP : IsNondegenerateEnd H u cylInf P 1) (R K κ : ℝ) (hκ : 0 < κ)
    (h : ∀ z, R ≤ ‖z‖ → |aCoord H (f z) - aCoord H (u z)| ≤ K * (1 + ‖z‖) ^ (-κ) ∧
      ‖proj H (f z) - proj H (u z)‖ ≤ K * (1 + ‖z‖) ^ (-κ)) :
    IsNondegenerateEnd H f cylInf P 1 := by
  sorry

end FiniteEnergyPlane
