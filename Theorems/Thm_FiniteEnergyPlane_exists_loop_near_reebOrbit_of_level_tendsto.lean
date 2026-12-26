import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Long annuli of small `dλ`-energy for converging contact forms (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures. Given `C`, `η > 0`, `m` and `ε > 0`, there are
`δ, h > 0` such that for all large `k` the following holds: if a finite-energy curve for `(Hs k, Js k)` on an annulus
`{R < |z| < R'}` has energy at most `C`, `dλ`-energy at most `δ` and actions at least `η`, then on every circle
`|z| = ρ` with `R e^{2πh} ≤ ρ ≤ R' e^{-2πh}` its loop is `ε`-close in `C^m` to a parametrized periodic orbit of `H` of period at most `C`. -/
theorem exists_loop_near_reebOrbit_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C η : ℝ) (hη : 0 < η) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ h > 0, ∀ᶠ k in atTop, ∀ (R R' : ℝ) (u : ℂ → V n), 0 < R →
      IsFiniteEnergyCurve (Hs k) (Js k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u →
      energy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal C →
      dlambdaEnergy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal δ →
      (∀ ρ : ℝ, R < ρ → ρ < R' → η ≤ loopAction (Hs k) u (ccwLoop ρ)) →
      ∀ ρ : ℝ, R * Real.exp (2 * π * h) ≤ ρ → ρ * Real.exp (2 * π * h) ≤ R' →
        ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∃ c : ℝ, ∀ i ≤ m, ∀ t : ℝ,
          ‖iteratedDeriv i (loopInS (Hs k) u (ccwLoop ρ)) t -
            iteratedDeriv i (fun t => Q.x (Q.T * t + c)) t‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
