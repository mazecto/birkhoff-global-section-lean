import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Closeness in the symplectization coordinates gives relative closeness in `V 1 = ℝ⁴`, to first order. Let `S = H⁻¹(1)` be
strictly star-shaped. There is `C > 0` such that for all `f, f₀ : ℂ → V 1` and `x` with `f x, f₀ x ≠ 0` whose symplectization coordinates
are differentiable at `x`: if these coordinates differ at `x` by at most `η ≤ 1/2`, their derivatives at `x` by at most `η'`, and the
derivative of those of `f₀` is at most `B`, then `‖f x - f₀ x‖ ≤ C η ‖f₀ x‖` and `‖Df(x) - Df₀(x)‖ ≤ C (η' + B η) ‖f₀ x‖`. -/
theorem exists_norm_sub_le_of_symplCoord_close (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₀ : ℂ → V 1) (x : ℂ) (η η' B : ℝ), f x ≠ 0 → f₀ x ≠ 0 →
      DifferentiableAt ℝ (fun y => symplCoord H (f y)) x →
      DifferentiableAt ℝ (fun y => symplCoord H (f₀ y)) x → η ≤ 1 / 2 →
      dist (symplCoord H (f x)) (symplCoord H (f₀ x)) ≤ η →
      ‖fderiv ℝ (fun y => symplCoord H (f y)) x - fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ η' →
      ‖fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ B →
      ‖f x - f₀ x‖ ≤ C * η * ‖f₀ x‖ ∧
        ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ C * (η' + B * η) * ‖f₀ x‖ := by
  sorry

end FiniteEnergyPlane
