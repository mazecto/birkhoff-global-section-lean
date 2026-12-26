import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Dilation of a punctured disc. Let `ρ > 0` and let `v` be smooth and `J`-holomorphic on the
punctured disc of radius `ρ`. Then `w z = v (ρ z)` is smooth and `J`-holomorphic on the punctured
unit disc, `Dw(z) = ρ Dv(ρ z)` for every `z`, and `w` on the punctured unit disc has the same
Dirichlet energy `∫ ‖D·‖²` as `v` on the punctured disc of radius `ρ`. -/
theorem contDiffOn_isJHolomorphicOn_comp_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (ρ : ℝ) (hρ : 0 < ρ) (v : ℂ → E)
    (hv : ContDiffOn ℝ ∞ v (ball 0 ρ \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 ρ \ {0}) v) :
    ContDiffOn ℝ ∞ (fun z => v ((ρ : ℂ) * z)) (ball 0 1 \ {0}) ∧
      JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ {0}) (fun z => v ((ρ : ℂ) * z)) ∧
      (∀ z, fderiv ℝ (fun z => v ((ρ : ℂ) * z)) z = ρ • fderiv ℝ v ((ρ : ℂ) * z)) ∧
      ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal (‖fderiv ℝ (fun z => v ((ρ : ℂ) * z)) z‖ ^ 2) =
        ∫⁻ z in ball 0 ρ \ {0}, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
