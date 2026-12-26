import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A finite-energy pseudoholomorphic half-plane with boundary on a disk in `S` closes up to a disk. Let `e`
embed a disk of radius `ρ > 1` into `S`, and `K ⊆ ball 0 ρ` be compact without zeros of the characteristic
field. Let `w` be smooth and nonvanishing on the closed upper half-plane, `J̃`-holomorphic with finite
energy in the open half-plane, nonconstant there, with `w x ∈ e(K)` for real `x`. Then there is a map `v`,
smooth and nonvanishing on the closed unit disk, `J̃`-holomorphic and nonconstant inside, with
`v(∂D) ⊆ e(K)` and `w x = v(e^{2πi(1/2 + arctan x/π)})` for every real `x`. -/
theorem exists_disk_of_halfPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw0 : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hb : ∀ x : ℝ, w x ∈ e '' K)
    (hnc : ∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v ∧
      (∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K) ∧
      (∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, v z₁ ≠ v z₂) ∧
      ∀ x : ℝ, w x = v (ccwLoop 1 (1 / 2 + Real.arctan x / π)) := by
  sorry

end FiniteEnergyPlane
