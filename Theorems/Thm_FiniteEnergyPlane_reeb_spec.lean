import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The Reeb field of `λ₀|S` (Hofer 1993, § 1; Hryniewicz 2014, § 2.1). On a strictly
star-shaped level `S`, `λ₀(X_H) > 0`, and `R = X_H / λ₀(X_H)` is tangent to `S`, satisfies
`λ₀(R) = 1`, and `ω₀(R, w) = 0` for every `w ∈ T_x S`. -/
theorem reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  sorry

end FiniteEnergyPlane
