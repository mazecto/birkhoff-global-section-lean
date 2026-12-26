import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `w` be a finite-energy `J̃`-holomorphic curve on `ℂ \ Γ`, `Γ` finite, in the symplectization of
`S ⊂ ℝ⁴`, with vanishing `dλ`-energy, `aCoord H ∘ w → -∞` at every point of `Γ`, and a nondegenerate
positive puncture at `∞` over a prime orbit `P` with `∫_{|z| = ρ} w*λ → P.T` as `ρ → ∞`. Then `Γ` is a
single point `z₁`, the projection of `w` lies in the image of `P`, `π ∂ₛw` vanishes identically, and
`∫_{|z| = ρ} w*λ = P.T` for every `ρ > ‖z₁‖`. -/
theorem exists_eq_singleton_of_dlambdaEnergy_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (P : ReebOrbit H) (hprime : P.IsPrime) (hinf : IsNondegenerateEnd H w cylInf P 1)
    (hact : Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 P.T))
    (hneg : ∀ z₀ ∈ Γ, Tendsto (fun z => aCoord H (w z)) (𝓝[≠] z₀) atBot)
    (hzero : dlambdaEnergy H (↑Γ)ᶜ w = 0) :
    ∃ z₁ : ℂ, Γ = {z₁} ∧ (∀ z ∉ Γ, proj H (w z) ∈ Set.range P.x ∧ piDs H w z = 0) ∧
      ∀ ρ : ℝ, ‖z₁‖ < ρ → loopAction H w (ccwLoop ρ) = P.T := by
  sorry

end FiniteEnergyPlane
