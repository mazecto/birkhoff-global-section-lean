import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer energy of a punctured disk with boundary at level zero. Let `Γ` be a finite subset of the
open unit disk and let `u` be smooth on the closed unit disk minus `Γ`, avoiding `0` there, and
`J̃`-holomorphic on the open disk minus `Γ`. If the `ℝ`-coordinate `a = aCoord ∘ u` vanishes on the
unit circle and tends to `-∞` at every point of `Γ`, then the Hofer energy of `u` on the punctured
disk is at most the action `∫ u*λ` of its boundary loop `t ↦ u(e^{2πit})`. -/
theorem energy_le_loopAction_of_aCoord_eq_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (hΓ₁ : (Γ : Set ℂ) ⊆ ball 0 1)
    (u : ℂ → V n) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ Γ))
    (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ Γ, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ) u)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (u z) = 0)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z) atBot) :
    energy H (ball 0 1 \ Γ) u ≤ ENNReal.ofReal (loopAction H u (ccwLoop 1)) := by
  sorry

end FiniteEnergyPlane
