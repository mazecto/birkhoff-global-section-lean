import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- If the first-order direction `W` of the surface `F(q, s)` along the orbit `y = e ∘ c` satisfies
`ω₀(W, W' - T DX_H W) < 0`, then `ω₀(∂_q F, ∂_s F) < 0` for small `q > 0`, uniformly in `s`. -/
theorem exists_omega0_polar_neg_of_boundary (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e N : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0) (q₀ : ℝ) (hq₀ : 0 < q₀)
    (hreg : ∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => proj H (e p.1 + p.2 • N p.1)) p ∧
        H (proj H (e p.1 + p.2 • N p.1)) = 1)
    (c : ℝ → ℂ) (hcC : ContDiff ℝ ∞ c) (hc1 : ∀ s, ‖c s‖ = 1) (hcp : ∀ s, c (s + 1) = c s)
    (ϑ : ℝ → ℝ) (hϑC : ContDiff ℝ ∞ ϑ) (hϑp : ∀ s, ϑ (s + 1) = ϑ s) (T : ℝ)
    (hy : ∀ s, HasDerivAt (fun s => e (c s)) (T • hamVF H (e (c s))) s)
    (W : ℝ → V 1) (hW : ∀ s, W s =
      Real.cos (ϑ s) • (-fderiv ℝ e (c s) (c s)) + Real.sin (ϑ s) • N (c s))
    (hneg : ∀ s, omega0 (W s) (deriv W s - T • fderiv ℝ (hamVF H) (e (c s)) (W s)) < 0) :
    ∃ δ > 0, δ ≤ q₀ ∧ ∀ q, 0 < q → q < δ → ∀ s,
      DifferentiableAt ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) ∧
      omega0 (fderiv ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) (1, 0))
        (fderiv ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) (0, 1)) < 0 := by
  sorry

end FiniteEnergyPlane
