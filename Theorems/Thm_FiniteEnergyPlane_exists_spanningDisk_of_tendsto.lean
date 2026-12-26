import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), § 3.1 (nearby levels). Let `Hs k → H` in `C^∞_loc`, all levels strictly star-shaped, and let `C` be a set
in all the levels. A spanning disk of `C` in `S` whose characteristic field has exactly one zero, positive and nicely elliptic, gives
such spanning disks of `C` in the levels of `Hs k`, with area at most that of the given disk plus any `η > 0` for large `k`. -/
theorem exists_spanningDisk_of_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set (V 1), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (C : Set (V 1)) (hC : ∀ k, ∀ y ∈ C, Hs k y = 1) (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H C e ρ)
    (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ e' : ℕ → ℂ → V 1,
      (∀ k, IsSpanningDisk (Hs k) C (e' k) r ∧ HasNicelyEllipticPoint (e' k) z₀ r) ∧
      ∀ᶠ k in atTop, diskArea (e' k) < diskArea e + ENNReal.ofReal η := by
  sorry

end FiniteEnergyPlane
