import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped ContDiff

/-- Let `a(s, t)` be smooth on `(s₀, ∞) × ℝ`, `1`-periodic in `t`, with derivatives of orders `1, 2, 3` bounded by
`B` and `Δa ≥ 0`. If `|∫₀¹ ∂ₛa(s, t) dt + T| ≤ C ∫₀¹ Δa(s, t) dt` for every `s > s₀`, then `∂ₛa + T`, `∂ₜa` and `Δa` are
bounded by `K e^{-μ(s - s₀)}`, where `μ > 0` and `K` depend only on `T, B, C`. -/
theorem exists_uniform_expDecay_fderiv_of_laplacian_nonneg (T B C : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ (s₀ : ℝ) (a : ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ a (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, a (s, t + 1) = a (s, t) ∧
        (∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k a (s, t)‖ ≤ B) ∧
        0 ≤ fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1)) →
      (∀ s > s₀, |(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) + T| ≤
        C * ∫ t in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1))) →
      ∀ s > s₀, ∀ t : ℝ,
        |fderiv ℝ a (s, t) (1, 0) + T| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        |fderiv ℝ a (s, t) (0, 1)| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1) ≤ K * Real.exp (-(μ * (s - s₀))) := by
  sorry

end FiniteEnergyPlane
