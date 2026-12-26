import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Negative punctures at points of `dλ`-energy concentration. Let every periodic Reeb orbit of period at most `C`
be nondegenerate. Let `u_k` be finite-energy `J̃`-holomorphic curves on `{|z| < R_k}`, `R_k → ∞`, with Hofer energy
at most `C`, and suppose `c_k · u_k` converge in `C^∞_loc(ℂ \ Γ)`, `Γ` finite, to a finite-energy curve `w` on
`ℂ \ Γ`. If `z₀ ∈ Γ` and, for some `η > 0`, every disk about `z₀` eventually carries `dλ`-energy at least `η` of
`u_k`, then `z₀` is a negative puncture of `w`, nondegenerate over an orbit of period at most `C`, and
`aCoord H ∘ w → -∞` at `z₀`. -/
theorem isNondegenerateEnd_cylEndAt_of_dlambdaEnergy_concentrates {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C : ℝ) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (u k))
    (hE : ∀ k, energy H (ball 0 (R k)) (u k) ≤ ENNReal.ofReal C)
    (Γ : Finset ℂ) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w) (c : ℕ → ℝ)
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (u k)) w (↑Γ)ᶜ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ Γ) (η : ℝ) (hη : 0 < η)
    (hmass : ∀ ρ > 0, ∀ᶠ k in atTop, ENNReal.ofReal η ≤ dlambdaEnergy H (ball z₀ ρ) (u k)) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H w (cylEndAt z₀) Q (-1) ∧
      Tendsto (fun z => aCoord H (w z)) (𝓝[≠] z₀) atBot := by
  sorry

end FiniteEnergyPlane
