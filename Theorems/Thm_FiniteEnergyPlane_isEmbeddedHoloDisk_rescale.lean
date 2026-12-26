import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rescaling the parameter disk of a spanning disk. Let `e` embed the disk of radius `ρ` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded
`J̃`-holomorphic disk with boundary loop `t ↦ e (c t)`, `c` in the disk of radius `r`, winding once around
`z₀`. For `s` with `1 ≤ s`, `r ≤ s` and `s < ρ`, the rescaled map `z ↦ e (s z)` embeds the disk of radius
`ρ / s` with the single positive nicely elliptic point `z₀ / s`, and `u` is an embedded `J̃`-holomorphic
disk for it with boundary loop `t ↦ e (s · (c t / s))`, `c / s` in the open unit disk, winding once around
`z₀ / s`. -/
theorem isEmbeddedHoloDisk_rescale (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 r) u c) (s : ℝ) (h1s : 1 ≤ s) (hrs : r ≤ s) (hsρ : s < ρ) :
    IsEmbeddedDisk H (fun z => e ((s : ℂ) * z)) (ρ / s) ∧
      HasNicelyEllipticPoint (fun z => e ((s : ℂ) * z)) (z₀ / s) (ρ / s) ∧
      IsEmbeddedHoloDisk H J (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u ∧
      HasDiskBoundary (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u (fun t => c t / s) := by
  sorry

end FiniteEnergyPlane
