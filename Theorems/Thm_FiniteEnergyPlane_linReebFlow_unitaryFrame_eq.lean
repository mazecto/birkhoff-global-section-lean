import Definitions.Def_FiniteEnergyPlane_Asymptotics

open FiniteEnergyPlane
open scoped ContDiff

/-- Let `Z` be a unitary frame of `ξ` along a periodic Reeb orbit `Q = (x, T)` in which the
asymptotic operator takes the form `A_Q(Z η) = Z(-J₀ η' - S∞ η)` for smooth `1`-periodic `η`. Let
`Ψ` be the fundamental solution of `S∞` and `Φ` the linearized Reeb flow along `Q`. Then
`Φ(T t)(Z(0) a) = Z(t)(Ψ(t) a)` for all `t` and `a`. -/
theorem FiniteEnergyPlane.linReebFlow_unitaryFrame_eq {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (Q : ReebOrbit H)
    (Z : ℝ → CauchyRiemannIndex.Vec n →L[ℝ] V n) (hZ : IsUnitaryXiFrame J Q Z)
    (Sinf : ℝ → CauchyRiemannIndex.Mat n)
    (hA : ∀ η : ℝ → CauchyRiemannIndex.Vec n, ContDiff ℝ ∞ η → Function.Periodic η 1 →
      ∀ t : ℝ, asympOp J Q (fun t => Z t (η t)) t =
        Z t (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ n) (deriv η t)) -
          Matrix.toEuclideanLin (Sinf t) (η t)))
    (Ψ : ℝ → CauchyRiemannIndex.Mat n) (hΨ : CauchyRiemannIndex.IsFundamentalSolution Sinf Ψ)
    (Φ : ℝ → V n →L[ℝ] V n) (hΦ : IsLinReebFlow Q Φ) :
    ∀ (t : ℝ) (a : CauchyRiemannIndex.Vec n),
      Φ (Q.T * t) (Z 0 a) = Z t (Matrix.toEuclideanLin (Ψ t) a) := by sorry
