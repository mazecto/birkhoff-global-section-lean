import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), pp. 1149–1151; Hofer (1993), Theorems 44 and 45. Let `e` immerse the
disk of radius `ρ` into `S`, let `1 < r < ρ`, and suppose that the characteristic field of `e` has a closed leaf in
the disk of radius `r`. In every neighbourhood of the image of the closed disk of radius `r` there is an immersed disk
with a closed leaf that bounds a domain containing exactly one zero, positive and nicely elliptic, and no closed
leaf. If `e` is injective on the disk of radius `ρ`, then the new disk can be taken to be embedded. -/
theorem exists_closedLeafDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsImmersedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (σ : ℝ → ℂ) (T : ℝ) (hσ : IsPeriodicLeaf e σ T) (hσr : Set.range σ ⊆ ball 0 r)
    (O : Set (V 1)) (hO : IsOpen O) (heO : e '' closedBall 0 r ⊆ O) :
    ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧ Set.MapsTo e' (ball 0 r) O ∧
      (Set.InjOn e (ball 0 ρ) → Set.InjOn e' (ball 0 r)) ∧
      ∃ (σ' : ℝ → ℂ) (T' : ℝ) (Ω : Set ℂ) (z₀ : ℂ), IsClosedLeafDisk e' r σ' T' Ω z₀ := by
  sorry

end FiniteEnergyPlane
