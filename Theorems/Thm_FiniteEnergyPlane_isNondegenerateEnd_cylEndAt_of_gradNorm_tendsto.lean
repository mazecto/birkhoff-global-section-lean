import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `C > 0` be such that every periodic Reeb orbit of period at most `C` is nondegenerate. Let `uₖ`
be finite-energy `J̃`-holomorphic planes with `E(uₖ) ≤ C`, let `cₖ > 0`, and suppose `cₖ • uₖ`
converge in `C^∞_loc(ℂ \ Γ)` to a finite-energy `J̃`-holomorphic curve `w` on `ℂ \ Γ`, `Γ` finite. If
`z₀ ∈ Γ` is a limit of points `ζₖ` with `gradNorm H uₖ (ζₖ) → ∞`, then `z₀` is a negative puncture of
`w`, nondegenerate over an orbit `Q` of period at most `C`: `aCoord H ∘ w → -∞` at `z₀`, and the
action of `w` along small counterclockwise circles about `z₀` is bounded below by a positive
constant. -/
theorem isNondegenerateEnd_cylEndAt_of_gradNorm_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C : ℝ) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (Γ : Finset ℂ) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve H J Set.univ (u k))
    (hE : ∀ k, energy H Set.univ (u k) ≤ ENNReal.ofReal C)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ Γ) (ζ : ℕ → ℂ) (hζ : Tendsto ζ atTop (𝓝 z₀))
    (hblow : Tendsto (fun k => gradNorm H (u k) (ζ k)) atTop atTop) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H w (cylEndAt z₀) Q (-1) ∧
      Tendsto (fun z => aCoord H (w z)) (𝓝[≠] z₀) atBot ∧
      ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ ρ ∈ Set.Ioo 0 r,
        η ≤ loopAction H w (fun t => z₀ + ccwLoop ρ t) := by
  sorry

end FiniteEnergyPlane
