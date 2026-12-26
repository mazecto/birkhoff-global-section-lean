import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `Γ` be a finite set and `u` a map of class `C¹` on the closed unit disk minus `Γ`,
`J`-holomorphic on the open disk minus `Γ`, where `J` is continuous along `u` and squares to `-1`
there. Then the derivative of `u` within the closed disk is complex linear for `J(u z)` at every point
of the closed disk minus `Γ`, boundary included. -/
theorem fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (Γ : Finset ℂ) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1 \ (Γ : Set ℂ)))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ),
      (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ (Γ : Set ℂ)) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) := by
  sorry

end FiniteEnergyPlane
