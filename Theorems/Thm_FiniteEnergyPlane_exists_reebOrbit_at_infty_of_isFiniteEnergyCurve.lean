import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Asymptotics at `∞` of a finite-energy curve with positive action (Hofer (1993); Hryniewicz (2014), § 2.2). Let `w` be a
finite-energy curve on `{r < |z|}` whose actions on the circles `|z| = ρ` lie in `[η, C]`, `η > 0`. Then these actions converge as
`ρ → ∞` to some `T ∈ [η, C]`, and for every sequence `ρ_j → ∞` a subsequence of the loops of `w` on `|z| = ρ_j` converges in `C^∞`
to a parametrization of a periodic orbit of period `T`. -/
theorem exists_reebOrbit_at_infty_of_isFiniteEnergyCurve {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C η : ℝ) (hη : 0 < η) (r : ℝ) (hr : 0 ≤ r) (w : ℂ → V n)
    (hw : IsFiniteEnergyCurve H J {z | r < ‖z‖} w)
    (hact : ∀ ρ : ℝ, r < ρ → η ≤ loopAction H w (ccwLoop ρ) ∧ loopAction H w (ccwLoop ρ) ≤ C) :
    ∃ T : ℝ, η ≤ T ∧ T ≤ C ∧ Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 T) ∧
      ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ Q : ReebOrbit H, Q.T = T ∧ ∃ d : ℝ,
          TendstoCInfty (fun j => loopInS H w (ccwLoop (ρ (φ j)))) (fun t => Q.x (Q.T * t + d)) := by
  sorry

end FiniteEnergyPlane
