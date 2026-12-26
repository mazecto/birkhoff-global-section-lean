import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A map `u`, of class `C¹` on the closed unit disk and `J`-holomorphic in the open disk, where
`J` is continuous along `u` and squares to `-1` on the closed disk: its derivative within the
closed disk is complex linear for `J(u z)` at every point of the closed disk, boundary included. -/
theorem fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) := by
  sorry

end FiniteEnergyPlane
