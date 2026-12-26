import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Filter Topology

/-- Derivative at `0` of `τ ↦ L τ 1 + J (B τ) (L τ i)`. -/
theorem hasDerivAt_dbar_expr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → X →L[ℝ] X) {L : ℝ → ℂ →L[ℝ] X} {B : ℝ → X} {L' : ℂ →L[ℝ] X} {B' : X}
    (hL : HasDerivAt L L' 0) (hB : HasDerivAt B B' 0) (hJ : DifferentiableAt ℝ J (B 0)) :
    HasDerivAt (fun τ => L τ 1 + J (B τ) (L τ Complex.I))
      (L' 1 + fderiv ℝ J (B 0) B' (L 0 Complex.I) + J (B 0) (L' Complex.I)) 0 := by
  sorry

end FiniteEnergyPlane
