import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0` and `A` a smooth real-linear
zeroth-order term on the closed unit disk `D`. Let `w` be a smooth solution on `D` of
`∂ₛw + i ∂ₜw + A w = 0` with `w(e^{2πit}) ∈ ℝ φ(t)`. If `w` vanishes at the points of a finite set
`Z₁` in the open disk and of a finite set `Z₂` on the unit circle with `2 #Z₁ + #Z₂ > 2k`, then
`w` vanishes identically on `D`. -/
theorem disk_riemannHilbert_eq_zero_of_zeros (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (w : ℂ → ℂ) (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t)
    (Z₁ Z₂ : Finset ℂ) (hZ₁ : ∀ z ∈ Z₁, z ∈ ball (0 : ℂ) 1) (hZ₂ : ∀ z ∈ Z₂, z ∈ sphere (0 : ℂ) 1)
    (hcard : 2 * k < 2 * Z₁.card + Z₂.card) (hzero : ∀ z ∈ Z₁ ∪ Z₂, w z = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0 := by
  sorry

end FiniteEnergyPlane
