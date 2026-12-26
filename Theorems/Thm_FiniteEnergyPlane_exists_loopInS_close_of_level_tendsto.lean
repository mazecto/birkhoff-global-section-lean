import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Closeness to a Reeb orbit passes to limits along converging levels. Let `Hs k → H` in
`C^∞_loc`, with strictly star-shaped levels, and let the rescaled maps `c k • u k` converge in
`C^∞_loc(W)` to `w`, all maps being smooth and nowhere zero. Let `P = (x, T)` be a periodic Reeb orbit
of `H` and `γ` a path in `W`. If for infinitely many `k` the path `proj ∘ u k ∘ γ` is uniformly
`ε`-close to some phase shift `x(T · + d)`, where `d` may depend on `k`, then so is `proj ∘ w ∘ γ`. -/
theorem exists_loopInS_close_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (P : ReebOrbit H)
    (W : Set ℂ) (hW : IsOpen W) (u : ℕ → ℂ → V n) (hu : ∀ k, ContDiffOn ℝ ∞ (u k) W)
    (hu0 : ∀ k, ∀ z ∈ W, u k z ≠ 0) (w : ℂ → V n) (hw : ContDiffOn ℝ ∞ w W)
    (hw0 : ∀ z ∈ W, w z ≠ 0) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∈ W) (ε : ℝ)
    (hclose : ∃ᶠ k in atTop, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) γ t - P.x (P.T * t + d)‖ ≤ ε) :
    ∃ d : ℝ, ∀ t : ℝ, ‖loopInS H w γ t - P.x (P.T * t + d)‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
