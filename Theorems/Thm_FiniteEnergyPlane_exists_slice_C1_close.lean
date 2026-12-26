import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric

/-- Let `Φ : ℝ × ℂ → E` be `C¹` on `(-ε, ε) × D̄`. Then the slices `Φ(τ, ·)` depend continuously on `τ` in the
`C¹` distance on the closed disk: for `τ₀ ∈ (-ε, ε)` and `η > 0`, every slice with `τ` close enough to `τ₀` is
within `η` of `Φ(τ₀, ·)`, together with its derivative within `D̄`, at every point of `D̄`. -/
theorem exists_slice_C1_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (Φ : ℝ × ℂ → E) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Ioo (-ε) ε) (η : ℝ) (hη : 0 < η) :
    ∃ σ > 0, ∀ τ ∈ Set.Ioo (-ε) ε, |τ - τ₀| < σ → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Φ (τ, z) - Φ (τ₀, z)‖ ≤ η ∧
      ‖fderivWithin ℝ (fun w => Φ (τ, w)) (closedBall 0 1) z -
        fderivWithin ℝ (fun w => Φ (τ₀, w)) (closedBall 0 1) z‖ ≤ η := by
  sorry

end FiniteEnergyPlane
