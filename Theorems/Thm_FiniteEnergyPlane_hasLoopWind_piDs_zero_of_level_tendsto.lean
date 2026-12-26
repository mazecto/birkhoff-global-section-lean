import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Winding number of the contact part for limits of fast planes along converging levels. Let
`Hs k → H` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels, let `u k` be fast finite-energy planes
for `(Hs k, Js k)`, and let the rescaled maps `c k • u k` converge in `C^∞_loc(W)` to a smooth nowhere
zero map `w`. If the circle `|z| = ρ` lies in `W` and `π ∂ₛw` has no zeros on it, then `π ∂ₛw` (in the
global frame of `ξ`) has winding number `0` along this circle. -/
theorem hasLoopWind_piDs_zero_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (W : Set ℂ) (hW : IsOpen W) (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (ρ : ℝ) (hρ : 0 < ρ) (hmem : ∀ t : ℝ, ccwLoop ρ t ∈ W)
    (hne : ∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) :
    HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0 := by
  sorry

end FiniteEnergyPlane
