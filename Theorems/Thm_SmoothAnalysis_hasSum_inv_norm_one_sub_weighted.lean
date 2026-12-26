import Mathlib

open Finset

namespace SmoothAnalysis

/-- For `|q| < 1`, with `bₖ = C(2k, k) / 4ᵏ`, the double series with the additional weight `2(n - k)` has the sum `q̄ / (|1 - q| (1 - q̄))`. -/
theorem hasSum_inv_norm_one_sub_weighted {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n + 1),
      (((k.centralBinom : ℝ) / 4 ^ k * (((n - k).centralBinom : ℝ) / 4 ^ (n - k)) * (2 * ((n : ℝ) - k)) : ℝ) : ℂ) *
      (q ^ k * (starRingEnd ℂ q) ^ (n - k))) (starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)) := by sorry

end SmoothAnalysis
