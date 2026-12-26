import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Let `p > 2`, `Sinf` a smooth symmetric loop with a winding window at `δ` (`δ` is not an
eigenvalue; eigenvalues below `δ` have winding `≤ 0`, those above have winding `≥ 1`), `S` a smooth
`1`-periodic coefficient exponentially asymptotic to `Sinf` that is the pull-back of a smooth
zero-order term on the plane, and `χ` a weight with slopes `π` and `δ`. Then
`∂ₛ + J₀ ∂ₜ + S + χ'(s)` is a bijection `W^{1,p} → L^p` on the cylinder. -/
theorem crApply_bijective_of_window (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (Sinf : ℝ → Mat 1) (hSinf : IsSymLoop Sinf) (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (δ : ℝ) (hδe : ∀ e, ¬ IsLoopEigen Sinf δ e)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k))
    (S : ℝ × ℝ → Mat 1) (hS : ∀ i j, ContDiff ℝ ∞ (fun x : ℝ × ℝ => S x i j))
    (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d) (hA : IsPlaneCoeff S)
    (χ : ℝ → ℝ) (hχ : IsSlopeWeight χ π δ) :
    (∀ w ∈ W1p p 1, crApply (fun x => S x + deriv χ x.1 • (1 : Mat 1)) w =ᵐ[cylMeasure] 0 →
        w = 0) ∧
      ∀ f : LpCyl 1 p, ∃ w ∈ W1p p 1,
        (f : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] crApply (fun x => S x + deriv χ x.1 • (1 : Mat 1)) w := by
  sorry

end FiniteEnergyPlane
