import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Let `Φ : X → Y` be `C¹` near `p₀` with `DΦ(p₀) = e` an isomorphism, and let `d k` be differentiable
on `B(p₀, R)` with `sup ‖D(d k)‖ → 0` there and `d k p₀ → 0`. Then there are `K, R₀ > 0` such that for every
`η ∈ (0, R₀]` there is `δ > 0` with: for all large `k` there is a map `Ψ`, continuous on
`B(Φ p₀, δ)`, with values in `B(p₀, η)` and `(Φ + d k) ∘ Ψ = id` on that ball, and
`‖p - Ψ y‖ ≤ K ‖y - (Φ + d k) p‖` for `p ∈ B(p₀, η)`, `y ∈ B(Φ p₀, δ)`. -/
theorem exists_uniform_rightInverse_of_fderiv_small {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Φ : X → Y) (d : ℕ → X → Y) (e : X ≃L[ℝ] Y) (p₀ : X) (R : ℝ) (hR : 0 < R)
    (hΦ : ContDiffAt ℝ 1 Φ p₀) (he : fderiv ℝ Φ p₀ = (e : X →L[ℝ] Y))
    (hd : ∀ k, ∀ p ∈ ball p₀ R, DifferentiableAt ℝ (d k) p)
    (hdu : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ p ∈ ball p₀ R, ‖fderiv ℝ (d k) p‖ ≤ ε)
    (hd0 : Tendsto (fun k => d k p₀) atTop (𝓝 0)) :
    ∃ K > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ η ∈ Set.Ioc 0 R₀, ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, ∃ Ψ : Y → X,
      ContinuousOn Ψ (ball (Φ p₀) δ) ∧
      (∀ y ∈ ball (Φ p₀) δ, Ψ y ∈ ball p₀ η ∧ Φ (Ψ y) + d k (Ψ y) = y) ∧
      ∀ p ∈ ball p₀ η, ∀ y ∈ ball (Φ p₀) δ, ‖p - Ψ y‖ ≤ K * ‖y - (Φ p + d k p)‖ := by
  sorry

end FiniteEnergyPlane
