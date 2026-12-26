import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For a graph chart `Φ` around a punctured disk `(Γ₀, u₀)` with nondegenerate negative ends, the
function `w(z) ‖pr₂ ∘ DΦ(z, 0)⁻¹‖ ‖π(z)‖` is in `L⁴(cylDiskMeasure Γ₀)`, where `w = cylWeight Γ₀` and
`π(z) = (J̃_{id} - J̃_0)(Φ (z, 0)) (DΦ(z, 0) (1, 0))` is the `ξ`-part of `∂ₛu₀`. -/
theorem memLp_graphChart_xiPart_weight (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    MemLp (fun z : ℂ => cylWeight Γ₀ z *
      ‖(ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Φ (z, 0)).inverse‖ *
        ‖((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)))‖) 4 (cylDiskMeasure Γ₀) := by
  sorry

end FiniteEnergyPlane
