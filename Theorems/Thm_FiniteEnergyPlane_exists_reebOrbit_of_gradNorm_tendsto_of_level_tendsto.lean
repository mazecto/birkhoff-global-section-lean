import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The limit at a point of gradient blow-up is a negative puncture (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures, let `u k` be finite-energy planes for `(Hs k, Js k)` of
energy at most `C`, and let translates `c k • u k` converge in `C^∞_loc(ℂ \ Γ)` to a finite-energy curve `w` for `(H, J)`. If the
gradients of `u k` blow up along some `ζ k → z₀ ∈ Γ`, then `a → -∞` at `z₀`, and there is a periodic orbit `Q` of `H` of
period at most `C` such that the actions of `w` on small counterclockwise circles about `z₀` tend to `Q.T` and the loops of
`w` on some sequence of such circles converge in `C^∞` to a parametrization of `Q`. -/
theorem exists_reebOrbit_of_gradNorm_tendsto_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C : ℝ) (Γ : Finset ℂ) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ Γ) (ζ : ℕ → ℂ) (hζ : Tendsto ζ atTop (𝓝 z₀))
    (hblow : Tendsto (fun k => gradNorm (Hs k) (u k) (ζ k)) atTop atTop) :
    Tendsto (fun z => aCoord H (w z)) (𝓝[≠] z₀) atBot ∧
      ∃ Q : ReebOrbit H, Q.T ≤ C ∧
        Tendsto (fun ρ : ℝ => loopAction H w (fun t => z₀ + ccwLoop ρ t)) (𝓝[>] 0) (𝓝 Q.T) ∧
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ ∃ d : ℝ,
          TendstoCInfty (fun j => loopInS H w (fun t => z₀ + ccwLoop (ρ j) t))
            (fun t => Q.x (Q.T * t + d)) := by
  sorry

end FiniteEnergyPlane
