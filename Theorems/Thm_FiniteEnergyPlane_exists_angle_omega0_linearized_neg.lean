import Definitions.Def_FiniteEnergyPlane_Compactness
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Along a periodic orbit of index at least `3` there is a smooth angle `α` that gains `2π` per period, such
that every field `w` tangent to `S` whose `ξ`-coordinate has argument `α` satisfies
`ω₀(w, w' - T DX_H w) < 0`. -/
theorem exists_angle_omega0_linearized_neg (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (himg : Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)))
    (hact : P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 1) = α s + 2 * π) ∧
      ∀ w : ℝ → V 1, Differentiable ℝ w →
        (∀ s, fderiv ℝ H (ofR4 (R.x (R.T * s))) (w s) = 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) ≠ 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) =
          (‖xiCoordC H (ofR4 (R.x (R.T * s))) (w s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) →
        ∀ s, omega0 (w s) (deriv w s -
          R.T • fderiv ℝ (hamVF H) (ofR4 (R.x (R.T * s))) (w s)) < 0 := by
  sorry

end FiniteEnergyPlane
