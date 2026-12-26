import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A function on the half-cylinder that tends to `0` in `C^∞` is eventually small and has small
Lipschitz constant: for every `η > 0` there is `S` such that `‖f p‖ ≤ η` and
`‖f p - f q‖ ≤ η ‖p - q‖` for all `p, q` with `p.1, q.1 ≥ S`. -/
theorem exists_norm_le_and_norm_sub_le_of_tendstoZeroCInfty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    (hf : TendstoZeroCInfty f) (η : ℝ) (hη : 0 < η) :
    ∃ S : ℝ, ∀ p q : ℝ × ℝ, S ≤ p.1 → S ≤ q.1 → ‖f p‖ ≤ η ∧ ‖f p - f q‖ ≤ η * ‖p - q‖ := by
  sorry

end FiniteEnergyPlane
