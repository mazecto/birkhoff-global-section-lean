import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Solutions of the linearized equation along an orbit of Conley–Zehnder index at least `3`
gain angle on any winding-one loop at a uniform positive rate. -/
theorem exists_angle_gain_of_isCZAtLeast_three (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hZ : IsUnitaryXiFrame J P Z)
    (hwind : ∀ ζ : ℝ → CauchyRiemannIndex.Vec 1, Continuous ζ → Function.Periodic ζ 1 →
        (∀ t : ℝ, ζ t ≠ 0) → ∀ k : ℤ,
          (HasXiLoopWind P (fun t => Z t (ζ t)) k ↔ HasLoopWind (fun t => vecToC (ζ t)) k))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSym : CauchyRiemannIndex.IsSymLoop Sinf)
    (hA : ∀ η : ℝ → CauchyRiemannIndex.Vec 1, ContDiff ℝ ∞ η → Function.Periodic η 1 →
        ∀ t : ℝ, asympOp J P (fun t => Z t (η t)) t =
          Z t (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv η t)) -
            Matrix.toEuclideanLin (Sinf t) (η t)))
    (E : ℝ → ℂ) (hE : HasLoopWind E 1) :
    ∃ r > 0, ∃ C : ℝ, ∀ ζ : ℝ → CauchyRiemannIndex.Vec 1,
      (∀ t : ℝ, HasDerivAt ζ
        (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * Sinf t) (ζ t)) t) →
      (∃ t : ℝ, ζ t ≠ 0) →
      ∃ θ : ℝ → ℝ, Continuous θ ∧
        (∀ t : ℝ, vecToC (ζ t) =
          (‖vecToC (ζ t)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
        ∀ β : ℝ → ℝ, Continuous β →
          (∀ t : ℝ, E t = (‖E t‖ : ℂ) * Complex.exp ((β t : ℂ) * Complex.I)) →
          ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → r * (t₁ - t₀) - C ≤ (θ t₁ - β t₁) - (θ t₀ - β t₀) := by
  sorry

end FiniteEnergyPlane
