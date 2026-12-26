import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_tendsto_loopAction_cwLoop
import Theorems.Thm_FiniteEnergyPlane_exists_norm_mul_gradNorm_le_near_puncture
import Theorems.Thm_FiniteEnergyPlane_isRemovablePuncture_of_tendsto_loopAction_zero
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInfty_cwLoop
import Theorems.Thm_FiniteEnergyPlane_tendsto_aCoord_of_tendsto_loopAction

section




open FiniteEnergyPlane MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) :
    IsRemovablePuncture H J u 0 1 ∨
      ∃ Q : ℝ, Q ≠ 0 ∧ Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 Q) ∧
        (0 < Q → Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atTop) ∧
        (Q < 0 → Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atBot) ∧
        ∀ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) → Tendsto ρ atTop (𝓝 0) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, P.T = |Q| ∧ ∃ c : ℝ,
            TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ (φ k))))
              (fun t => P.x (Q * t + c)) := by
  obtain ⟨Q, hQ⟩ := exists_tendsto_loopAction_cwLoop H hH J hJ u hu
  have hG := exists_norm_mul_gradNorm_le_near_puncture H hH J hJ u hu
  by_cases h0 : Q = 0
  · subst h0
    exact Or.inl (isRemovablePuncture_of_tendsto_loopAction_zero H hH J hJ u hu hG hQ)
  · have ha := tendsto_aCoord_of_tendsto_loopAction H hH J hJ u hu hG Q hQ
    exact Or.inr ⟨Q, h0, hQ, ha.1, ha.2, fun ρ hρ hρ0 =>
      exists_subseq_tendstoCInfty_cwLoop H hH J hJ u hu hG Q h0 hQ ρ hρ hρ0⟩

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Wendl, Theorem 9.8 (p. 157), without the nondegenerate and Morse–Bott clause; Hofer 1993,
§ 3. Let `u` be a finite-energy `J̃`-holomorphic curve on the punctured unit disc. Either the
puncture is removable, or the actions `Q(ρ)` of the clockwise loops `t ↦ u(ρ e^{-2π i t})` converge
as `ρ → 0⁺` to a charge `Q ≠ 0`. In the second case `a(u(z)) → +∞` as `z → 0` if `Q > 0`
(positive puncture) and `a(u(z)) → -∞` if `Q < 0` (negative puncture). Moreover, for every
`ρ_k → 0⁺` a subsequence of the loops `t ↦ proj(u(ρ_k e^{-2π i t}))` converges in `C^∞` to
`t ↦ x(Q t + c)` for a periodic Reeb orbit `(x, |Q|)`. (One loop orientation, clockwise around
`0` as for Wendl's positive ends `ϕ₊`, is used for both signs, so at a negative puncture the
limit `x(Q t + c)` with `Q < 0` runs the orbit backward; Wendl parametrizes negative ends by `ϕ₋`.) -/
theorem punctured_disk_asymptotics {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) :
    IsRemovablePuncture H J u 0 1 ∨
      ∃ Q : ℝ, Q ≠ 0 ∧ Tendsto (fun ρ => loopAction H u (cwLoop 0 ρ)) (𝓝[>] 0) (𝓝 Q) ∧
        (0 < Q → Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atTop) ∧
        (Q < 0 → Tendsto (fun z => aCoord H (u z)) (𝓝[≠] 0) atBot) ∧
        ∀ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) → Tendsto ρ atTop (𝓝 0) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, P.T = |Q| ∧ ∃ c : ℝ,
            TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ (φ k))))
              (fun t => P.x (Q * t + c)) := by
  first
  | exact _root_.solution H hH J hJ u hu
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
