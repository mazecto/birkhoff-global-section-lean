import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, Remark 2.6: a unitary frame of `ξ` along `P` exists, and in any such frame `Z`
the asymptotic operator takes the form `-J₀ ∂ₜ - S∞(t)` for a smooth loop `S∞` of symmetric
matrices: `A_P (Z η) = Z (-J₀ η' - S∞ η)`. Moreover `P` is nondegenerate if and only if
`-J₀ ∂ₜ - S∞` is nondegenerate in the sense of `CauchyRiemannIndex.IsNondegenerate`. -/
theorem asympOp_frame_bridge {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) :
    (∃ Z : ℝ → CauchyRiemannIndex.Vec n →L[ℝ] V n, IsUnitaryXiFrame J P Z) ∧
      ∀ Z : ℝ → CauchyRiemannIndex.Vec n →L[ℝ] V n, IsUnitaryXiFrame J P Z →
        ∃ Sinf : ℝ → CauchyRiemannIndex.Mat n, CauchyRiemannIndex.IsSymLoop Sinf ∧
          (∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) ∧
          (∀ η : ℝ → CauchyRiemannIndex.Vec n, ContDiff ℝ ∞ η → Function.Periodic η 1 →
            ∀ t : ℝ, asympOp J P (fun t => Z t (η t)) t =
              Z t (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ n) (deriv η t)) -
                Matrix.toEuclideanLin (Sinf t) (η t))) ∧
          (P.IsNondegenerate ↔ CauchyRiemannIndex.IsNondegenerate Sinf) := by
  sorry

end FiniteEnergyPlane
