import Definitions.Def_FiniteEnergyPlane_TubeFamily
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Eigen-windings through a unitary frame of winding one. Let `M` be a unitary frame of `ξ`
along the periodic Reeb orbit `P` such that a nowhere-vanishing loop `ζ` has winding `k` iff `M ζ`
has winding `k + 1` in the global frame, and let `Sinf` be a smooth symmetric loop with
`A_P (M η) = M (-J₀ η' - Sinf η)` for smooth `1`-periodic `η`. If every eigenfunction of
`-J₀ ∂ₜ - Sinf` for the eigenvalue `μ` has winding `k`, then `μ` is an eigenvalue of `A_P` and every
eigenvector for `μ` has winding `k + 1`. -/
theorem hasEigenWind_succ_of_unitaryXiFrame {H : V 1 → ℝ} (J : V 1 → V 1 →L[ℝ] V 1)
    (P : ReebOrbit H) (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hM : IsUnitaryXiFrame J P M)
    (hwind : ∀ ζ : ℝ → CauchyRiemannIndex.Vec 1, Continuous ζ → Function.Periodic ζ 1 →
      (∀ t : ℝ, ζ t ≠ 0) → ∀ k : ℤ,
        (HasXiLoopWind P (fun t => M t (ζ t)) (k + 1) ↔ HasLoopWind (fun t => vecToC (ζ t)) k))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (hA : ∀ η : ℝ → CauchyRiemannIndex.Vec 1, ContDiff ℝ ∞ η → Function.Periodic η 1 →
      ∀ t : ℝ, asympOp J P (fun t => M t (η t)) t =
        M t (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv η t)) -
          Matrix.toEuclideanLin (Sinf t) (η t)))
    (μ : ℝ) (k : ℤ) (h : HasLoopEigenWind Sinf μ k) :
    HasEigenWind J P μ (k + 1) := by
  sorry

end FiniteEnergyPlane
