import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- The Cauchy–Riemann equations in the coordinates `a = aCoord ∘ U`, `w = proj ∘ U`. If `U` is
differentiable at `z`, `U z ≠ 0` and `∂ₛU + J̃(U) ∂ₜU = 0` at `z`, then `∂ₛa = λ_w(∂ₜw)`, `∂ₜa = -λ_w(∂ₛw)` and
`π ∂ₛw + J(w) π ∂ₜw = 0` at `z`, where `π v = v - λ_w(v) R(w)`. -/
theorem crEquations_aCoord_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : ℂ → V n) (z : ℂ)
    (hd : DifferentiableAt ℝ U z) (hz : U z ≠ 0)
    (hU : JHolomorphic.dbarJ (Jtilde H J) U z = 0) :
    ds (fun y => aCoord H (U y)) z =
        liouville (proj H (U z)) (dt (fun y => proj H (U y)) z) ∧
      dt (fun y => aCoord H (U y)) z =
        -liouville (proj H (U z)) (ds (fun y => proj H (U y)) z) ∧
      piXi H (proj H (U z)) (ds (fun y => proj H (U y)) z) +
        J (proj H (U z)) (piXi H (proj H (U z)) (dt (fun y => proj H (U y)) z)) = 0 := by
  sorry

end FiniteEnergyPlane
