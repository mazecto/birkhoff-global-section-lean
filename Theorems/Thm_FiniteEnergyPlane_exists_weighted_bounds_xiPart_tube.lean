import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Weighted bounds for the contact component of the derivative of a tube. Let `x : ℂ × ball 0 ρ → S` be smooth with
`x(z, 0) = proj (u z)`, where `u` has an asymptotic eigenvalue `μ < lam < 0` at `∞`, and suppose that in the coordinates
`ζ = e^{2π(s+it)}` the map `x` converges exponentially in `C^∞`, uniformly in `w`, to a `1`-periodic `X(t, w)`. Let
`V(ζ, w)(a, b)` be the projection of `Dx(ζ, w)(a, b)` to the contact plane at `x(ζ, w)`, written as `J̃_{id} - J̃_0`. Then on a
smaller tube `V(ζ, w)(a, b)` and its differences at two points `(ζ, w)`, `(ζ', w')` with `‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2` are bounded in the
cylindrical weights, with the factor `(1 + ‖ζ‖) ^ (lam / 2π) + ‖w‖` in front of the tangential slot `a`. -/
theorem exists_weighted_bounds_xiPart_tube (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (μ : ℝ) (v : ℝ → V 1)
    (huv : HasAsymptoticEigenvector H J u cylInf P 1 μ v) (lam : ℝ) (hlam : μ < lam) (hlam0 : lam < 0)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (x : ℂ × ℂ → V 1) (hx : ContDiffOn ℝ ∞ x (univ ×ˢ ball (0 : ℂ) ρ))
    (hxS : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, x p ∈ energySurface H) (hx0 : ∀ z, x (z, 0) = proj H (u z))
    (X : ℝ × ℂ → V 1) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) ρ))
    (hXper : ∀ (t : ℝ) (w : ℂ), X (t + 1, w) = X (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => x (cylInf q.1 q.2.1, q.2.2) - X (q.2.1, q.2.2)) ρ b) :
    ∃ ρ' > 0, ρ' < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ, w)) - Jtilde H (fun _ => 0) (x (ζ, w))) (fderiv ℝ x (ζ, w) (a, b))‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖ζ‖)) + ‖b‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ, w)) - Jtilde H (fun _ => 0) (x (ζ, w))) (fderiv ℝ x (ζ, w) (a, b)) - (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ', w')) - Jtilde H (fun _ => 0) (x (ζ', w'))) (fderiv ℝ x (ζ', w') (a, b))‖ ≤
          C * ((((1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖ζ‖)) + (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) * ‖b‖) := by
  sorry

end FiniteEnergyPlane
