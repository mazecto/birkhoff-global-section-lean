import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Limits of `C¹` maps on the closed unit disk `D` with geometrically small increments. Let `fₙ` be
`C¹` on `D` with `|fₙ₊₁ z - fₙ z| ≤ b 2⁻ⁿ` and `‖Dfₙ₊₁(z) - Dfₙ(z)‖ ≤ b 2⁻ⁿ` for all `z ∈ D`
(derivatives within `D`). Then there is `g`, `C¹` on `D`, with `fₙ → g` and `Dfₙ → Dg` uniformly on
`D`, and `|g z - f₀ z| ≤ 2b`, `‖Dg(z) - Df₀(z)‖ ≤ 2b` on `D`. -/
theorem exists_limit_contDiffOn_one_closedBall_of_geometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ → ℂ → E)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closedBall 0 1)) (b : ℝ)
    (hb : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f (n + 1) z - f n z‖ ≤ b * 2⁻¹ ^ n ∧
      ‖fderivWithin ℝ (f (n + 1)) (closedBall 0 1) z - fderivWithin ℝ (f n) (closedBall 0 1) z‖ ≤
        b * 2⁻¹ ^ n) :
    ∃ g : ℂ → E, ContDiffOn ℝ 1 g (closedBall 0 1) ∧
      TendstoUniformlyOn f g atTop (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closedBall 0 1))
        (fderivWithin ℝ g (closedBall 0 1)) atTop (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z - f 0 z‖ ≤ 2 * b ∧
        ‖fderivWithin ℝ g (closedBall 0 1) z - fderivWithin ℝ (f 0) (closedBall 0 1) z‖ ≤ 2 * b := by
  sorry

end FiniteEnergyPlane
