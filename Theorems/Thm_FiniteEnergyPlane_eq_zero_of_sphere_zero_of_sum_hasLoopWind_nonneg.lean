import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `Γ₀` be a finite subset of the open unit disk and `f` a function on the closed unit disk minus
`Γ₀`, `C¹` up to the unit circle, smooth inside and real on the unit circle, with
`|∂ₛf + i ∂ₜf| ≤ M |f|` near every point. Suppose that `f` has winding number `m w₀` along the small
counterclockwise circles around each `w₀ ∈ Γ₀`, with `∑ m w₀ ≥ 0`. If `f` vanishes at a point of the unit
circle, then `f` vanishes identically. -/
theorem eq_zero_of_sphere_zero_of_sum_hasLoopWind_nonneg (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hfs : ContDiffOn ℝ ∞ f (ball 0 1 \ (Γ₀ : Set ℂ)))
    (hM : ∀ z₀ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ ρ > (0 : ℝ), ∃ M : ℝ,
      ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∩ ball z₀ ρ,
        ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ ≤ M * ‖f z‖)
    (hreal : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) (m : ℂ → ℤ)
    (hm : ∀ w₀ ∈ Γ₀, ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => f (w₀ + ccwLoop ρ t)) (m w₀))
    (hsum : 0 ≤ ∑ w₀ ∈ Γ₀, m w₀) (z₁ : ℂ) (hz₁ : z₁ ∈ sphere (0 : ℂ) 1) (hfz : f z₁ = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), f z = 0 := by
  sorry

end FiniteEnergyPlane
