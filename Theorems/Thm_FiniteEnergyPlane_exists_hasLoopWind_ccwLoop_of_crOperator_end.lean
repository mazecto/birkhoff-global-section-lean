import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `E, B` be the coefficients, of fibre orientation `σ`, of a real Cauchy–Riemann operator
`u ↦ E ∂ₓu - ∂_y u + B u` on a punctured disk around `w₀`, equal near `w₀` to `∂ₛ + J₀ ∂ₜ + S(t)` in a frame
`N` whose first vector has winding number `d`. Let `u` be a solution, not identically zero near `w₀`, with
`|u| ≤ C e^{δ s}` near `w₀`, where `δ` is an eigenvalue of `-J₀ ∂ₜ - S` of winding number `k`. Write
`u = Re f + (Im f) E 1`. Then along all small counterclockwise circles around `w₀`, `f` has winding number
`-(σ d + k')` for some `k' ≤ k`. -/
theorem exists_hasLoopWind_ccwLoop_of_crOperator_end (w₀ : ℂ) (r : ℝ) (hr : 0 < r) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (E B : ℂ → ℂ →L[ℝ] ℂ)
    (hE : ContDiffOn ℝ ∞ E (ball w₀ r \ {w₀})) (hB : ContDiffOn ℝ ∞ B (ball w₀ r \ {w₀}))
    (hE2 : ∀ z ∈ ball w₀ r \ {w₀},
      (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ ∧ 0 < (σ : ℝ) * (E z 1).im)
    (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : CauchyRiemannIndex.IsSymLoop S) (hS' : ∀ i j, ContDiff ℝ ∞ (fun t => S t i j))
    (hN : ContDiff ℝ ∞ N) (hNp : Function.Periodic N 1) (hNi : ∀ t, Function.Injective (N t))
    (hEnd : ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))))
    (d : ℤ) (hd : HasLoopWind (fun t => N t (EuclideanSpace.single (Sum.inl 0) 1)) d)
    (δ : ℝ) (k : ℤ) (hδ : HasLoopEigenWind S δ k) (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (ball w₀ r \ {w₀}))
    (heq : ∀ z ∈ ball w₀ r \ {w₀},
      E z (fderiv ℝ u z 1) - fderiv ℝ u z Complex.I + B z (u z) = 0)
    (hne : ∀ ε > (0 : ℝ), ∃ z ∈ ball w₀ ε, z ≠ w₀ ∧ u z ≠ 0)
    (hgrow : ∃ C s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ‖u (cylEndAt w₀ s t)‖ ≤ C * Real.exp (δ * s))
    (f : ℂ → ℂ) (hf : ∀ z ∈ ball w₀ r \ {w₀}, u z = ((f z).re : ℂ) + ((f z).im : ℂ) * E z 1) :
    ∃ k' ≤ k, ∃ r' > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r',
      HasLoopWind (fun t => f (w₀ + ccwLoop ρ t)) (-(σ * d + k')) := by
  sorry

end FiniteEnergyPlane
