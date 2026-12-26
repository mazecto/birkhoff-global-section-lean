import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Images of half-strips with the lower edge on `S` stay in a fixed compact set away from `0`.
Let `v k` be `C¹` and nonvanishing on the closed half-strip `{0 ≤ Im z ≤ π, Re z < R k}`, map the
lower edge `x < R k` into the level `S = H⁻¹(1)`, and satisfy `|∇v k| ≤ C` on the open half-strip.
Then one compact set `K' ⊆ ℝ²ⁿ⁺² \ {0}` contains the image of every `v k`. -/
theorem exists_isCompact_mapsTo_strip_of_gradNorm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ energySurface H)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∃ K' : Set (V n), IsCompact K' ∧ K' ⊆ {y | y ≠ 0} ∧
      ∀ k, Set.MapsTo (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k} K' := by
  sorry

end FiniteEnergyPlane
