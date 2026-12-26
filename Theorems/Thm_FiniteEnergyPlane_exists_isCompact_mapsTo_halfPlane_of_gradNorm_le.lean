import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Images of half-disk maps with boundary on `S` and bounded gradient stay in a fixed compact subset of
`ℝ²ⁿ⁺² \ {0}` over every compact part of the closed upper half-plane. Let `R k → ∞` and let `v k` be `C¹`
and nonvanishing on the closed half-disk `{0 ≤ Im z, |z| < R k}`, with real boundary points mapped into
`S = H⁻¹(1)` and `|∇v k| ≤ 2` on the interior. Then for every compact `Q` in the closed upper half-plane
there is a compact set `K'` not containing `0` such that `v k` maps `Q` into `K'` for all large `k`. -/
theorem exists_isCompact_mapsTo_halfPlane_of_gradNorm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∃ K' : Set (V n), IsCompact K' ∧
      K' ⊆ {y | y ≠ 0} ∧ ∀ᶠ k in atTop, Set.MapsTo (v k) Q K' := by
  sorry

end FiniteEnergyPlane
