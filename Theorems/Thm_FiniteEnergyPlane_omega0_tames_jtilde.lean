import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The standard symplectic form and the symplectization structure. At every `y ≠ 0`, `ω₀` is
compatible with `J̃(y)`: `ω₀(v, J̃ v) > 0` for `v ≠ 0`, and `ω₀(J̃ v, J̃ w) = ω₀(v, w)`. -/
theorem omega0_tames_jtilde {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (y : V n) (hy : y ≠ 0) :
    (∀ v : V n, v ≠ 0 → 0 < omega0 v (Jtilde H J y v)) ∧
      ∀ v w : V n, omega0 (Jtilde H J y v) (Jtilde H J y w) = omega0 v w := by
  sorry

end FiniteEnergyPlane
