import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform bounds in the round sphere. Let `e` embed the disk of radius `ρ` into the round sphere, let `K` be a compact set in that
disk on which the characteristic field has no zero and whose image lies in an open half-space not containing the origin. Let `Ω` be
open with a smooth map `Θ` to the unit circle whose differential is a positive multiple of `e*λ₀`, and suppose that every
differentiable curve in `K` is tangent to the characteristic field wherever it is not in `Ω`. Fix three distinct values. Then all embedded
holomorphic disks `u` with boundary loop `c` in `K`, with `Θ ∘ c` of degree `1` and with `Θ(c(0))`, `Θ(c(1/4))`, `Θ(c(1/2))`
equal to the three values, map into one compact set that misses `0`, and their gradients are uniformly bounded. -/
theorem exists_gradNorm_le_of_isEmbeddedHoloDisk_round (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃) :
    ∃ Q : Set (V 1), IsCompact Q ∧ (0 : V 1) ∉ Q ∧ ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ),
      IsEmbeddedHoloDisk roundH roundJ e z₀ K u → HasDiskBoundary e z₀ K u c →
      HasLoopWind (fun t => Θ (c t)) 1 → Θ (c 0) = θ₁ → Θ (c (1 / 4)) = θ₂ → Θ (c (1 / 2)) = θ₃ →
      (∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ Q) ∧ ∀ z ∈ ball (0 : ℂ) 1, gradNorm roundH u z ≤ M := by
  sorry

end FiniteEnergyPlane
