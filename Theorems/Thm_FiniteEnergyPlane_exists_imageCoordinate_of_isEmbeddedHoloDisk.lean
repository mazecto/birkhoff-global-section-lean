import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk with boundary
loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. Then there are `δ > 0` and a real function `θ` on
maps such that, among such disks `w` that are `δ`-close to `u` in `C¹` on the closed disk, `θ w` determines the
image `w(D̄)`, and `θ` is continuous at each of them for the `C¹` distance on the closed disk. -/
theorem exists_imageCoordinate_of_isEmbeddedHoloDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ : ℝ) (θ : (ℂ → V 1) → ℝ), 0 < δ ∧
      (∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        θ w = θ w' → w '' closedBall 0 1 = w' '' closedBall 0 1) ∧
      (∀ w : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ∀ η > 0, ∃ σ > 0, ∀ w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          |θ w' - θ w| < η) := by
  sorry

end FiniteEnergyPlane
