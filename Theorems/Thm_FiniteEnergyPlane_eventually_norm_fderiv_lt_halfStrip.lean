import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Decay of the derivative along the end of a `J̃`-holomorphic half-strip with both edges on
`e(K)`. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no
zero of the characteristic field of `e`. Let `v` be smooth and nonvanishing on the closed
half-strip `{0 ≤ Im z ≤ π, Re z < s₀}`, `J̃`-holomorphic on its interior, with both edges mapped
into `e(K)`, finite `dλ`-energy and `|∇v| ≤ C` on the interior. Then `‖Dv(z)‖ → 0` as `Re z → -∞`
in the open strip. -/
theorem eventually_norm_fderiv_lt_halfStrip (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (s₀ : ℝ)
    (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀})
    (hv₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < s₀ → v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v)
    (hb : ∀ x : ℝ, x < s₀ → v x ∈ e '' K ∧ v (x + π * Complex.I) ∈ e '' K)
    (hE : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v < ⊤) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₀ → gradNorm H v z ≤ C) :
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₁ → ‖fderiv ℝ v z‖ < ε := by
  sorry

end FiniteEnergyPlane
