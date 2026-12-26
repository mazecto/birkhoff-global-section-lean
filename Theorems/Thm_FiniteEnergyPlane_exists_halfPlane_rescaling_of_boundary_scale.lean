import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rescaling a pseudoholomorphic disk at a boundary point to the upper half-plane. Let `u` be smooth and
nonvanishing on the closed unit disk and `J̃`-holomorphic inside. Let `ζ` be a point of the closed disk and
`R, ε, D` numbers with `0 ≤ D`, `1 + D ≤ R`, `(1 - |ζ|) R ≤ D`, `|∇u| ≤ 2R` on the open disk within distance
`ε` of `ζ`, and `|∇u(p)| ≥ R/2` at a point `p` of the open disk with `|p - ζ| R ≤ 1`. Then there are `t` and a
map `v` of the closed upper half-plane, smooth, nonvanishing, `J̃`-holomorphic in the open half-plane, with
energy at most that of `u` on the disk, real boundary values `v x = u(e^{2πi(t + arctan(x/2R)/π)})`,
`|∇v| ≤ 2` where `Im z > 0` and `|z| ≤ εR - D`, and `|∇v(w)| ≥ 1/8` at a point `w` with `Im w > 0` and
`|w| ≤ 2(1 + D)`. -/
theorem exists_halfPlane_rescaling_of_boundary_scale (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) (R ε D : ℝ) (hD0 : 0 ≤ D) (hRD : 1 + D ≤ R)
    (hD : (1 - ‖ζ‖) * R ≤ D)
    (hloc : ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ‖ ≤ ε → gradNorm H u y ≤ 2 * R)
    (p : ℂ) (hp : p ∈ ball (0 : ℂ) 1) (hpζ : ‖p - ζ‖ * R ≤ 1) (hpR : R ≤ 2 * gradNorm H u p) :
    ∃ t : ℝ, ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧ (∀ z : ℂ, 0 ≤ z.im → v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} v ∧
      energy H {z | 0 < z.im} v ≤ energy H (ball 0 1) u ∧
      (∀ x : ℝ, v x = u (ccwLoop 1 (t + Real.arctan (x / (2 * R)) / π))) ∧
      (∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε * R - D → gradNorm H v z ≤ 2) ∧
      ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ 2 * (1 + D) ∧ 1 ≤ 8 * gradNorm H v w := by
  sorry

end FiniteEnergyPlane
