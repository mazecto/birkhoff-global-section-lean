import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Lemma 33 (the energy bound). Let `e` embed the disk of radius `ρ` into `S`, and let `r < ρ`. An
embedded `J̃`-holomorphic disk with boundary loop in `e({|z| ≤ r})` has Hofer energy at most the positive
part of the `dλ₀`-area of `e` on the disk of radius `r`. -/
theorem energy_le_area_ball (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hrρ : r < ρ) (z₀ : ℂ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (closedBall 0 r) u) :
    energy H (ball 0 1) u ≤ ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) := by
  sorry

end FiniteEnergyPlane
