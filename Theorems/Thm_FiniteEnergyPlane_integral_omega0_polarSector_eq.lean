import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

/-- Stokes' formula for `ω₀` on a polar sector of the unit disk touching the unit circle. Let `W : ℂ → V n`
be `C²` on the closed unit disk, `0 < r₁ < 1` and `θ₁ < θ₂ ≤ θ₁ + 1`. The integral of `W*ω₀ =
ω₀(∂ₛW, ∂ₜW) ds dt` over the sector `{ρ e^{2πiθ} : r₁ < ρ < 1, θ₁ < θ < θ₂}` equals the integral of
`W*λ₀` over its positively oriented boundary: the outer arc on the unit circle, minus the inner arc of
radius `r₁`, minus the radial side at angle `θ₂`, plus the radial side at angle `θ₁`. -/
theorem integral_omega0_polarSector_eq {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1) :
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) =
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) -
        (∫ θ in θ₁..θ₂, liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)) -
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₂)) (deriv (fun s => W (ccwLoop s θ₂)) ρ)) +
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₁)) (deriv (fun s => W (ccwLoop s θ₁)) ρ)) := by
  sorry

end FiniteEnergyPlane
