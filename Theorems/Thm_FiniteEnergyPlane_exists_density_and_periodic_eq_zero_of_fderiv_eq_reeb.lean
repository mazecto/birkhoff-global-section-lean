import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **The linearized Reeb flow in a tube around a nondegenerate orbit.** Let `Q = (x, T)` be a nondegenerate periodic Reeb
orbit on the strictly star-shaped `S = H⁻¹(1) ⊂ ℝ⁴`, and `y (t, b) ∈ S`, `t ∈ ℝ`, `|b| < c`, a smooth family, `1`-periodic in `t`,
with `y (t, 0) = x (c₀ - T t)` and with injective derivative at `(t, 0)`. Let `X` be a smooth vector field in the variables
`(t, b)` with `X (t, 0) = ∂ₜ` that `y` maps to `-T R`, `R` the Reeb field, and let `L t : ℂ → ℂ` be the derivative at `b = 0` of
the `b`-component of `X (t, b)`. Then there is a smooth `1`-periodic function `a` without zeros with `a' = -tr (L) a`, and
`v' = L v` has no nonzero `1`-periodic solution. -/
theorem exists_density_and_periodic_eq_zero_of_fderiv_eq_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) (hQ : Q.IsNondegenerate) (c : ℝ) (hc : 0 < c) (c₀ : ℝ) (y : ℝ × ℂ → V 1)
    (X : ℝ × ℂ → ℝ × ℂ) (hy : ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c))
    (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c)) (hyp : ∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b))
    (hyS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1)
    (hy0 : ∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) (hX0 : ∀ t : ℝ, X (t, 0) = (1, 0))
    (hyX : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b))))
    (hyi : ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) :
    (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ Function.Periodic a 1 ∧ (∀ t, a t ≠ 0) ∧
      ∀ t, deriv a t = -((fderiv ℝ X (t, 0) (0, 1)).2.re + (fderiv ℝ X (t, 0) (0, Complex.I)).2.im) * a t) ∧
    ∀ v : ℝ → ℂ, (∀ t, HasDerivAt v (fderiv ℝ X (t, 0) (0, v t)).2 t) → Function.Periodic v 1 →
      ∀ t, v t = 0 := by
  sorry

end FiniteEnergyPlane
