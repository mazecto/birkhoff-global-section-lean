import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `w` be a finite-energy `J̃`-holomorphic curve on `ℂ \ Γ` (`Γ` finite) with positive
`dλ`-energy, a nondegenerate positive puncture at `∞` and nondegenerate negative punctures at the
points of `Γ`. Let `f n` be smooth nonvanishing maps on the balls `B(0, r n)` with `r n → ∞`,
converging to `w` in `C^∞_loc(ℂ \ Γ)`, such that for all large `n` the `ξ`-component `π ∂ₛ(f n)`
(`piDs`) vanishes nowhere on `B(0, r n)`. Then `wind_∞(w, ∞) = 1` in the global frame. -/
theorem hasWindInfAt_one_of_tendstoCInftyLocOn_of_piDs_ne_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w) (P : ReebOrbit H)
    (hinf : IsNondegenerateEnd H w cylInf P 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H w (cylEndAt z) Pz (-1))
    (hpos : dlambdaEnergy H (↑Γ)ᶜ w ≠ 0)
    (f : ℕ → ℂ → V 1) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (ball 0 (r n))) (hf0 : ∀ n, ∀ z ∈ ball (0 : ℂ) (r n), f n z ≠ 0)
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) (r n), piDs H (f n) z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn f w (↑Γ)ᶜ) :
    HasWindInfAt H w cylInf 1 1 := by
  sorry

end FiniteEnergyPlane
