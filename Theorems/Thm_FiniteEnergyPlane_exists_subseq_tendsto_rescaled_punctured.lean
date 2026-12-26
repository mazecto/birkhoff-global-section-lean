import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of the normalized rescalings at a puncture. Let `u` be a finite-energy
`J̃`-holomorphic curve on the punctured unit disc with the gradient bound
`|z| |∇u(z)| ≤ C` for `0 < |z| < r`, and let `ρ_k → 0⁺`. Then along a subsequence the maps
`z ↦ e^{-2a(u(ρ_k))} u(ρ_k z)` converge in `C^∞_loc(ℂ \ {0})` to a finite-energy
`J̃`-holomorphic curve `w` on `ℂ \ {0}` with zero `dλ`-energy. -/
theorem exists_subseq_tendsto_rescaled_punctured {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J {z | z ≠ 0} w ∧
      dlambdaEnergy H {z | z ≠ 0} w = 0 ∧
      JHolomorphic.TendstoCInftyLocOn
        (fun j z => Real.exp (-2 * aCoord H (u ((ρ (φ j) : ℝ) : ℂ))) • u (((ρ (φ j) : ℝ) : ℂ) * z))
        w {z | z ≠ 0} := by
  sorry

end FiniteEnergyPlane
