import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `u` be differentiable and nonzero on a punctured neighbourhood of `w ∈ ℂ`. In the coordinates
`z = w + e^{-2π(s+it)}` let `aCoord H (u) + Ts - d` and `proj H (u) - X(t)` decay like `e^{-bs}` in
`C^∞`, where `T, b > 0` and `X` is any function of `t`. Let `Ψ x : ℝ⁴ → ℂ²` be real-linear maps,
continuous in `x ∈ S = H⁻¹(1)`, with `(Ψ x x)₁ = 1/2`. Then
`Re (Ψ_{proj u(z)} (e^{-2a(u(z))} Du(z)(z - w)))₁ > 0` for all `z ≠ w` close to `w`. -/
theorem exists_re_frame_fderiv_pos_of_expDecay (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V 1) (w : ℂ) (r₁ : ℝ) (hr₁ : 0 < r₁)
    (hu : ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r₁ → DifferentiableAt ℝ u z ∧ u z ≠ 0)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (X : ℝ → V 1)
    (hA : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u (cylEndAt w) p + T * p.1 - d) b)
    (hW : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u (cylEndAt w) p - X p.2) b)
    (Ψ : V 1 → V 1 →L[ℝ] ℂ × ℂ) (hΨ : ContinuousOn Ψ (energySurface H))
    (hΨx : ∀ x ∈ energySurface H, (Ψ x x).1 = 1 / 2) :
    ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      0 < (Ψ (proj H (u z)) (Real.exp (-(2 * aCoord H (u z))) • fderiv ℝ u z (z - w))).1.re := by
  sorry

end FiniteEnergyPlane
