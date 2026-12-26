import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic half-plane with boundary on `{0} × S` and vanishing
`dλ`-energy is constant. Let `w` be smooth and nonvanishing on the closed upper half-plane,
`J̃`-holomorphic with finite Hofer energy on the open upper half-plane, with `w(x) ∈ S` for real
`x` and `|∇w|` bounded. If the `dλ`-energy of `w` on the open upper half-plane is `0`, then `w`
is constant on the closed upper half-plane. -/
theorem eq_of_halfPlane_dlambdaEnergy_eq_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw₀ : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hS : ∀ x : ℝ, w x ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → w z₁ = w z₂ := by
  sorry

end FiniteEnergyPlane
