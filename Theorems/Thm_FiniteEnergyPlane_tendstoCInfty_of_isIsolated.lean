import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Wendl, Lemma 9.18 (p. 170). Let `u` be a finite-energy `J̃`-holomorphic curve on the punctured
unit disc whose puncture is not removable, and suppose that along some radii `ρ_k → 0⁺` the
clockwise loops `t ↦ proj(u(ρ_k e^{-2π i t}))` converge in `C^∞` to `t ↦ x(σ T t + c)`, `σ = ±1`,
for a periodic Reeb orbit `P = (x, T)`. If `P` is isolated, then for every `m` and `ε > 0`, all
loops of sufficiently small radius are within `ε` in `C^m` of some reparametrization
`t ↦ x(σ T t + c')`. -/
theorem tendstoCInfty_of_isIsolated {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (hnr : ¬ IsRemovablePuncture H J u 0 1)
    (P : ReebOrbit H) (hP : P.IsIsolated) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0)) (c : ℝ)
    (hconv : TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ k)))
      (fun t => P.x (σ * P.T * t + c))) :
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c' : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedDeriv j (loopInS H u (cwLoop 0 r)) t -
        iteratedDeriv j (fun t => P.x (σ * P.T * t + c')) t‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
