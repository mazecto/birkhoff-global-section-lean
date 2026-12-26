import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of the normalized rescalings of a finite-energy plane (Hofer 1993, p. 537). Let `u` be
a finite-energy `J̃`-holomorphic plane such that `|z| · |∇u(z)|` (the `ℝ`-invariant norm
`gradNorm`) is bounded on `ℂ`, and let `R_k > 0`, `R_k → ∞`. Put
`u_k(z) = e^{-2 a(u(R_k))} u(R_k z)`. Then a subsequence `u_{k_j}` converges in `C^∞_loc(ℂ \ {0})` to
a finite-energy `J̃`-holomorphic curve `w` on `ℂ \ {0}` with `∫_{ℂ \ {0}} w^*dλ = 0`. -/
theorem exists_subseq_tendsto_rescaled_plane {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ * gradNorm H u z ≤ C) (R : ℕ → ℝ) (hR0 : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J {z | z ≠ 0} w ∧
      dlambdaEnergy H {z | z ≠ 0} w = 0 ∧
      JHolomorphic.TendstoCInftyLocOn
        (fun j z => Real.exp (-2 * aCoord H (u ((R (φ j) : ℝ) : ℂ))) • u (((R (φ j) : ℝ) : ℂ) * z))
        w {z | z ≠ 0} := by
  sorry

end FiniteEnergyPlane
