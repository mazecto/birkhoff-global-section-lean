import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `ℝ`-invariant gradient norm under a holomorphic change of variables. If `f : ℂ → ℂ` is
complex differentiable at `w` and `aCoord H ∘ u`, `proj H ∘ u` are differentiable at `f w`, then
`|∇(u ∘ f)(w)| = |f'(w)| · |∇u(f w)|`, where `|∇·|` is `gradNorm H`. -/
theorem gradNorm_comp_of_differentiableAt {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (f : ℂ → ℂ)
    (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (ha : DifferentiableAt ℝ (fun y => aCoord H (u y)) (f w))
    (hp : DifferentiableAt ℝ (fun y => proj H (u y)) (f w)) :
    gradNorm H (fun z => u (f z)) w = ‖deriv f w‖ * gradNorm H u (f w) := by
  sorry

end FiniteEnergyPlane
