import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Near the orbit, Reeb trajectories in the tube `(τ, a) ↦ proj H (x(τ) + Z(τ/T) a)` stay
quadratically close, over a fixed time window, to solutions of the linearized equation. -/
theorem exists_tubeCoords_near_linearized (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hZ : IsUnitaryXiFrame J P Z)
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSym : CauchyRiemannIndex.IsSymLoop Sinf)
    (hA : ∀ η : ℝ → CauchyRiemannIndex.Vec 1, ContDiff ℝ ∞ η → Function.Periodic η 1 →
        ∀ t : ℝ, asympOp J P (fun t => Z t (η t)) t =
          Z t (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv η t)) -
            Matrix.toEuclideanLin (Sinf t) (η t)))
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, ∀ ε > 0, ∃ W : Set (V 1), IsOpen W ∧ Set.range P.x ⊆ W ∧
      ∀ y : ℝ → V 1, IsReebTrajectory H y → y 0 ∈ W →
        ∃ (τ₀ : ℝ) (a₀ : CauchyRiemannIndex.Vec 1) (τ : ℝ → ℝ)
          (a ζ : ℝ → CauchyRiemannIndex.Vec 1),
          ‖a₀‖ < ε ∧ (y 0 ∉ Set.range P.x → a₀ ≠ 0) ∧
          (∀ t : ℝ, HasDerivAt ζ
            (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * Sinf t) (ζ t)) t) ∧
          ζ (τ₀ / P.T) = a₀ ∧
          ContinuousOn τ (Set.Icc (-L) L) ∧ ContinuousOn a (Set.Icc (-L) L) ∧
          ∀ σ ∈ Set.Icc (-L) L,
            y σ = proj H (P.x (τ σ) + Z (τ σ / P.T) (a σ)) ∧
            |τ σ - τ₀ - σ| ≤ C * ‖a₀‖ ∧
            ‖a₀‖ ≤ C * ‖ζ ((τ₀ + σ) / P.T)‖ ∧ ‖ζ ((τ₀ + σ) / P.T)‖ ≤ C * ‖a₀‖ ∧
            ‖a σ - ζ ((τ₀ + σ) / P.T)‖ ≤ C * ‖a₀‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
