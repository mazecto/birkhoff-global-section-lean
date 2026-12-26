import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- (d) Nonzero charge: under the gradient bound, along any `ρ_k → 0⁺` a subsequence of the loops
`t ↦ proj(u(ρ_k e^{-2π i t}))` converges in `C^∞` to `t ↦ x(Q t + c)` for a periodic Reeb orbit
`(x, |Q|)`. -/
theorem exists_subseq_tendstoCInfty_cwLoop {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C)
    (Q : ℝ) (hQ0 : Q ≠ 0) (hQ : Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 Q))
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, P.T = |Q| ∧ ∃ c : ℝ,
      TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ (φ k)))) (fun t => P.x (Q * t + c)) := by
  sorry

end FiniteEnergyPlane
