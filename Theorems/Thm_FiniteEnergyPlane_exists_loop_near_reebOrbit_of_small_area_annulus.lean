import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder (ETDS 2002), Theorem 1.1; Hryniewicz (Trans. AMS 2012), Lemma 4.11, on a bounded
annulus. Let `C, e, η > 0`, with `e` smaller than each period at most `C` of a periodic Reeb orbit and than each
difference of two distinct such periods. Then for all `m` and `ε > 0` there is `h > 0` with the following property.
If `u` is a finite-energy `J̃`-holomorphic curve on `{R < |z| < R'}` with energy at most `C`, `dλ`-energy at most
`e`, and action at least `η` on every counterclockwise circle `|z| = ρ`, `R < ρ < R'`, then for
`R e^{2πh} ≤ ρ ≤ R' e^{-2πh}` the loop `t ↦ proj(u(ρ e^{2πit}))` is `C^m`-`ε`-close to `t ↦ x(Tt + c)` for some
periodic orbit `(x, T)` with `T ≤ C` and some phase `c`. -/
theorem exists_loop_near_reebOrbit_of_small_area_annulus {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C e η : ℝ) (he : 0 < e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (he₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T|)
    (hη : 0 < η) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (R R' : ℝ) (u : ℂ → V n), 0 < R →
      IsFiniteEnergyCurve H J {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u →
      energy H {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal C →
      dlambdaEnergy H {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal e →
      (∀ ρ : ℝ, R < ρ → ρ < R' → η ≤ loopAction H u (ccwLoop ρ)) →
      ∀ ρ : ℝ, R * Real.exp (2 * π * h) ≤ ρ → ρ * Real.exp (2 * π * h) ≤ R' →
        ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∃ c : ℝ, ∀ k ≤ m, ∀ t : ℝ,
          ‖iteratedDeriv k (loopInS H u (ccwLoop ρ)) t -
            iteratedDeriv k (fun t => Q.x (Q.T * t + c)) t‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
