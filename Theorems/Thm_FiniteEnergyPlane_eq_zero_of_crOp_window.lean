import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Let `Sinf` be a smooth symmetric loop with a winding window at `δ`, `S` a smooth `1`-periodic
coefficient exponentially asymptotic to `Sinf` and of plane form, and `χ` a weight with slopes `π`
and `δ`. Then every bounded smooth `1`-periodic solution `g` of `(∂ₛ + J₀ ∂ₜ + S + χ') g = 0` with
`∂ₛ g, ∂ₜ g ∈ L^p` (`2 < p < ∞`) vanishes identically. -/
theorem eq_zero_of_crOp_window (p : ℝ≥0∞) (hp : 2 < p) (hp' : p ≠ ⊤)
    (Sinf : ℝ → Mat 1) (hSinf : IsSymLoop Sinf) (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (δ : ℝ) (hδe : ∀ e, ¬ IsLoopEigen Sinf δ e)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k))
    (S : ℝ × ℝ → Mat 1) (hS : ∀ i j, ContDiff ℝ ∞ (fun x : ℝ × ℝ => S x i j))
    (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d) (hA : IsPlaneCoeff S)
    (χ : ℝ → ℝ) (hχ : IsSlopeWeight χ π δ)
    (g : ℝ × ℝ → Vec 1) (hg : ContDiff ℝ ∞ g) (hgper : ∀ s t : ℝ, g (s, t + 1) = g (s, t))
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B)
    (heq : ∀ x, crOp (fun x => S x + deriv χ x.1 • (1 : Mat 1)) g x = 0)
    (hgs : MemLp (partialS g) p cylMeasure) (hgt : MemLp (partialT g) p cylMeasure) :
    ∀ x, g x = 0 := by
  sorry

end FiniteEnergyPlane
