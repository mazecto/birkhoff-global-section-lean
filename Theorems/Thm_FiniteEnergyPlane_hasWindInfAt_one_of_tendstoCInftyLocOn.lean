import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `uₖ` be a sequence in `fastPlaneSet H J P K γ` whose shifts `e^{-2aₖ(2)} • uₖ` converge in
`C^∞_loc(ℂ \ Γ)` to a finite-energy `J̃`-holomorphic curve `w` on `ℂ \ Γ`, with `Γ` a finite subset of
the closed unit disk. If `w` has a nondegenerate positive puncture at `∞` over `P` and positive
`dλ`-energy, then `wind_∞(w, ∞) = 1` in the global frame. -/
theorem hasWindInfAt_one_of_tendstoCInftyLocOn (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (K : Set (V 1)) (γ : ℝ)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ fastPlaneSet H J P K γ)
    (Γ : Finset ℂ) (hΓ : ∀ z ∈ Γ, ‖z‖ ≤ 1) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (hconv : JHolomorphic.TendstoCInftyLocOn
      (fun k z => Real.exp (-(2 * aCoord H (u k 2))) • u k z) w (↑Γ)ᶜ)
    (hinf : IsNondegenerateEnd H w cylInf P 1) (hpos : dlambdaEnergy H (↑Γ)ᶜ w ≠ 0) :
    HasWindInfAt H w cylInf 1 1 := by
  sorry

end FiniteEnergyPlane
