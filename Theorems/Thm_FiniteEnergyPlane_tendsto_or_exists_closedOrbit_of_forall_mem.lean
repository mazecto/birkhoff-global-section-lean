import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Limits of a half-orbit in a compact planar set with at most one zero. Let `Φ` be the flow of a compactly supported `C¹` vector
field `X` on the plane, let `K` be a compact set in which `X` has no zero other than `z₀`, and let the forward half-orbit of `x` lie in `K`.
Then it tends to `z₀`, or its limit set contains the whole orbit, in `K`, of a point `y` with `X y ≠ 0` that is periodic or
tends to `z₀` in both time directions. -/
theorem tendsto_or_exists_closedOrbit_of_forall_mem (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X)
    (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (z₀ : ℂ) (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀)
    (x : ℂ) (hx : ∀ t ≥ 0, Φ t x ∈ K) :
    Tendsto (fun t => Φ t x) atTop (𝓝 z₀) ∨
      ∃ y, X y ≠ 0 ∧ (∀ t, Φ t y ∈ K ∧ MapClusterPt (Φ t y) atTop fun s => Φ s x) ∧
        ((∃ T > 0, ∀ t, Φ (t + T) y = Φ t y) ∨
          (Tendsto (fun t => Φ t y) atTop (𝓝 z₀) ∧ Tendsto (fun t => Φ t y) atBot (𝓝 z₀))) := by
  sorry

end FiniteEnergyPlane
