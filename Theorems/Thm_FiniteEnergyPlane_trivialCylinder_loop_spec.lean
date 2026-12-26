import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Coordinates and loops of a reparametrized trivial cylinder. Let `P = (x, T)` be a periodic
Reeb orbit, `k ∈ ℤ`, `c ∈ ℂ \ {0}`, and `F(z) = F_P(c z^k)` on `ℂ \ {0}`. Then `F(z) ≠ 0` and
`a(F(z)) = (T / 2π) log |c z^k|`; the loop `t ↦ proj F(e^{2π i t})` is `t ↦ x(k T t + c')` for some
`c' ∈ ℝ`; and its action is `k T`. -/
theorem trivialCylinder_loop_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (k : ℤ) (c : ℂ) (hc : c ≠ 0) :
    (∀ z : ℂ, z ≠ 0 → trivialCylinder P (c * z ^ k) ≠ 0 ∧
      aCoord H (trivialCylinder P (c * z ^ k)) = P.T / (2 * π) * Real.log ‖c * z ^ k‖) ∧
    ∃ c' : ℝ, (∀ t : ℝ, loopInS H (fun z => trivialCylinder P (c * z ^ k)) (ccwLoop 1) t =
        P.x (k * P.T * t + c')) ∧
      loopAction H (fun z => trivialCylinder P (c * z ^ k)) (ccwLoop 1) = k * P.T := by
  sorry

end FiniteEnergyPlane
