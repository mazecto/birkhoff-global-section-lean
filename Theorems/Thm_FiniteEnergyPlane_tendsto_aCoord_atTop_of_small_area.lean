import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 4.16. Let `T > 0` and let `0 < γ` be smaller than every
period at most `T` of a periodic Reeb orbit. Let `rₖ → 0⁺`, `e > 0` and `N`, and let `vₖ` be
finite-energy `J̃`-holomorphic planes with energy at most `T`, `dλ`-energy at most `γ` on
`{|z| > rₖ}`, action `∫_{|z| = ρ} vₖ*λ ≥ e` on every counterclockwise circle of radius `ρ > rₖ`,
and `aCoord H ∘ vₖ ≥ -N` everywhere. Then `aCoord H ∘ vₖ → +∞` uniformly on every compact subset
of `ℂ \ {0}`. -/
theorem tendsto_aCoord_atTop_of_small_area {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (T γ e N : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ T → γ < Q.T) (he : 0 < e)
    (r : ℕ → ℝ) (hr0 : ∀ k, 0 < r k) (hr : Tendsto r atTop (𝓝 0)) (v : ℕ → ℂ → V n)
    (hv : ∀ k, IsFiniteEnergyCurve H J Set.univ (v k))
    (hE : ∀ k, energy H Set.univ (v k) ≤ ENNReal.ofReal T)
    (hdl : ∀ k, dlambdaEnergy H {z | r k < ‖z‖} (v k) ≤ ENNReal.ofReal γ)
    (hact : ∀ k, ∀ ρ : ℝ, r k < ρ → e ≤ loopAction H (v k) (ccwLoop ρ))
    (hN : ∀ k z, -N ≤ aCoord H (v k z)) :
    ∀ Kc : Set ℂ, IsCompact Kc → (0 : ℂ) ∉ Kc →
      ∀ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Kc, M ≤ aCoord H (v k z) := by
  sorry

end FiniteEnergyPlane
