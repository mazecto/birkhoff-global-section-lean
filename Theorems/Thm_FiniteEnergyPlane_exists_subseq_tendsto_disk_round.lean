import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Proposition 34, for the round sphere with the standard complex structure. Let `e` embed the disk
of radius `ρ` into the round sphere, let `K` be a compact set in that disk on which the characteristic field has no zero and whose
image lies in an open half-space not containing the origin, and let `z₀ ∉ K`. Let `Ω` be open with a smooth map `Θ` to the unit circle whose
differential is a positive multiple of `e*λ₀`, and suppose that every differentiable curve in `K` is tangent to the
characteristic field wherever it is not in `Ω`. Consider embedded holomorphic disks with boundary
loops `c ν` in `K`, winding once around `z₀`, with `Θ ∘ c ν` of degree `1`, and with `Θ(c ν(0))`, `Θ(c ν(1/4))` and `Θ(c ν(1/2))` equal to
three fixed distinct values. A subsequence converges in `C^∞` on the closed disk to an embedded
holomorphic disk with boundary loop in `K ∩ Ω`, winding once around `z₀`. -/
theorem exists_subseq_tendsto_disk_round (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ) (hz₀ : z₀ ∉ K)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩρ : Ω ⊆ ball 0 ρ) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ ν, IsEmbeddedHoloDisk roundH roundJ e z₀ K (u ν))
    (hc : ∀ ν, HasDiskBoundary e z₀ K (u ν) (c ν)) (hcΘ : ∀ ν, HasLoopWind (fun t => Θ (c ν t)) 1)
    (hc' : ∀ ν, Θ (c ν 0) = θ₁ ∧ Θ (c ν (1 / 4)) = θ₂ ∧ Θ (c ν (1 / 2)) = θ₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      TendstoCInftyLocWithin (fun ν => u (φ ν)) v (closedBall 0 1) ∅ ∧
      IsEmbeddedHoloDisk roundH roundJ e z₀ (K ∩ Ω) v := by
  sorry

end FiniteEnergyPlane
