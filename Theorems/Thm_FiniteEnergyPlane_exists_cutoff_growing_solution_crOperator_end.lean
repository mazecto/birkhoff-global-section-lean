import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `E, B` be coefficients of a real Cauchy–Riemann operator `u ↦ E ∂ₓu - ∂_y u + B u` on a punctured
disk around `w₀`, equal near `w₀` to `∂ₛ + J₀ ∂ₜ + S(t)` in a frame `N`, and let `e` be an eigenfunction of
`-J₀ ∂ₜ - S` for the eigenvalue `μ`. There is a map `ψ`, smooth off `w₀` and supported in the disk of radius
`r / 2`, equal to `e^{μ s} N(t) e(t)` near `w₀`, whose image under the operator is a smooth map `g` supported
in the same disk and vanishing near `w₀`. -/
theorem exists_cutoff_growing_solution_crOperator_end (w₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (E B : ℂ → ℂ →L[ℝ] ℂ)
    (hE : ContDiffOn ℝ ∞ E (ball w₀ r \ {w₀})) (hB : ContDiffOn ℝ ∞ B (ball w₀ r \ {w₀}))
    (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : CauchyRiemannIndex.IsSymLoop S) (hS' : ∀ i j, ContDiff ℝ ∞ (fun t => S t i j))
    (hN : ContDiff ℝ ∞ N) (hNp : Function.Periodic N 1) (hNi : ∀ t, Function.Injective (N t))
    (hEnd : ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))))
    (μ : ℝ) (e : ℝ → CauchyRiemannIndex.Vec 1) (he : IsLoopEigen S μ e) :
    ∃ ψ g : ℂ → ℂ, ContDiffOn ℝ ∞ ψ {w₀}ᶜ ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → ψ z = 0) ∧
      ContDiff ℝ ∞ g ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → g z = 0) ∧
      (∃ ε > (0 : ℝ), ∀ z, ‖z - w₀‖ < ε → g z = 0) ∧
      (∀ z ∈ ball w₀ r \ {w₀},
        E z (fderiv ℝ ψ z 1) - fderiv ℝ ψ z Complex.I + B z (ψ z) = g z) ∧
      ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ψ (cylEndAt w₀ s t) = Real.exp (μ * s) • N t (e t) := by
  sorry

end FiniteEnergyPlane
