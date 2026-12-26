import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform interior `C^m` bounds for `J̃`-holomorphic disks with bounded derivative and images in
a fixed compact set. Let `K' ⊆ ℝ²ⁿ⁺² \ {0}` be compact. Suppose that for all large `k` the map
`v k` is smooth and `J̃`-holomorphic on the disk `B(z₀, r)`, maps it into `K'`, and satisfies
`‖Dv k‖ ≤ C` there. Then for every `m` the `m`-th derivatives of `v k` are bounded on `B(z₀, r/4)`
uniformly in all large `k`. -/
theorem exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (K' : Set (V n)) (hK'c : IsCompact K') (hK'0 : K' ⊆ {y | y ≠ 0}) (C : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) (ball z₀ r))
    (hhol : ∀ᶠ k in atTop, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball z₀ r) (v k))
    (hmaps : ∀ᶠ k in atTop, Set.MapsTo (v k) (ball z₀ r) K')
    (hder : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, ‖fderiv ℝ (v k) z‖ ≤ C) :
    ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ (r / 4),
      ‖iteratedFDeriv ℝ m (v k) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
