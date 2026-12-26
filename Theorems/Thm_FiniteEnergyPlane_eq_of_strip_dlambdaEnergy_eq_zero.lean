import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A `J̃`-holomorphic strip with both edges on `{0} × S`, bounded gradient and vanishing
`dλ`-energy is constant. Let `w` be smooth and nonvanishing on the closed strip
`{0 ≤ Im z ≤ π}`, `J̃`-holomorphic on the open strip, with `w(x) ∈ S` and `w(x + iπ) ∈ S` for
real `x`, and `|∇w|` bounded on the open strip. If the `dλ`-energy of `w` on the open strip is
`0`, then `w` is constant on the closed strip. -/
theorem eq_of_strip_dlambdaEnergy_eq_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hw₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w)
    (hS : ∀ x : ℝ, w x ∈ energySurface H ∧ w (x + π * Complex.I) ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → z₁.im ≤ π → 0 ≤ z₂.im → z₂.im ≤ π → w z₁ = w z₂ := by
  sorry

end FiniteEnergyPlane
