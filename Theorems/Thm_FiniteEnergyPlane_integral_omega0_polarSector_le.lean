import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

/-- The `ω₀`-integral of a map over a polar sector touching the unit circle, bounded by the action of its
outer arc and the size of the map on the rest of the boundary. Let `W : ℂ → V n` be `C²` on the closed
unit disk, `0 < r₁ < 1` and `θ₁ < θ₂ ≤ θ₁ + 1`. Suppose `‖W‖ ≤ B` and `‖DW‖ ≤ M` (derivative within the
closed disk) on the inner arc `{r₁ e^{2πiθ} : θ₁ ≤ θ ≤ θ₂}` and on the two radial sides
`{ρ e^{2πiθⱼ} : r₁ ≤ ρ ≤ 1}`. Then the integral of `ω₀(∂ₛW, ∂ₜW)` over the open sector
`{ρ e^{2πiθ} : r₁ < ρ < 1, θ₁ < θ < θ₂}` is at most the action `∫_{θ₁}^{θ₂} W*λ₀` of the outer arc plus
`(2n + 2) B M (2π(θ₂ - θ₁) + 2(1 - r₁))` (and the integrand is integrable on the sector). -/
theorem integral_omega0_polarSector_le {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ B M : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1)
    (hB : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖W z‖ ≤ B)
    (hM : ∀ z ∈ (fun θ => ccwLoop r₁ θ) '' Icc θ₁ θ₂ ∪ (fun ρ => ccwLoop ρ θ₁) '' Icc r₁ 1 ∪
      (fun ρ => ccwLoop ρ θ₂) '' Icc r₁ 1, ‖fderivWithin ℝ W (closedBall 0 1) z‖ ≤ M) :
    IntegrableOn (fun z => omega0 (ds W z) (dt W z))
        ((fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂)) ∧
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) ≤
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) +
        (2 * n + 2) * B * M * (2 * π * (θ₂ - θ₁) + 2 * (1 - r₁)) := by
  sorry

end FiniteEnergyPlane
