import Mathlib

open Finset

namespace SmoothAnalysis

/-- For `|q| < 1`, `1/|1 - q|` is the sum over `n` of `∑ₖ bₖ bₙ₋ₖ qᵏ q̄ⁿ⁻ᵏ`, where `bₖ = C(2k, k) / 4ᵏ`. -/
theorem hasSum_inv_norm_one_sub {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n + 1), (((k.centralBinom : ℝ) / 4 ^ k * (((n - k).centralBinom : ℝ) / 4 ^ (n - k)) : ℝ) : ℂ) *
      (q ^ k * (starRingEnd ℂ q) ^ (n - k))) ((‖1 - q‖⁻¹ : ℝ) : ℂ) := by sorry

end SmoothAnalysis
