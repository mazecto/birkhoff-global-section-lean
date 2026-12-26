import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `Φ` be the flow of a compactly supported `C¹` vector field `X` on the plane and let `K` be a compact invariant set
whose only zero of `X` is `z₀`, where no orbit other than `z₀` tends to `z₀` in forward time. Suppose that every closed
orbit in `K` that is not a zero is the orbit of `y₀`. Then every point of `K` that is not `z₀` and not on the orbit of `y₀` tends to `z₀` in backward time. -/
theorem tendsto_atBot_of_periodic_boundary (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K) (z₀ : ℂ)
    (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀) (hsrc : ∀ x ≠ z₀, ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z₀))
    (y₀ : ℂ) (hy₀ : X y₀ ≠ 0)
    (honly : ∀ y ∈ K, ∀ T > 0, Φ T y = y → X y ≠ 0 → y ∈ range fun t => Φ t y₀)
    (x : ℂ) (hx : x ∈ K) (hxz : x ≠ z₀) (hxy : x ∉ range fun t => Φ t y₀) :
    Tendsto (fun t => Φ t x) atBot (𝓝 z₀) := by
  sorry

end FiniteEnergyPlane
