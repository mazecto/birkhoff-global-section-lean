import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Oscillation bound on half-balls centred on the real axis, `p > 2`. There is a constant `C`
such that for every real `x₀`, every `r > 0` and every `g`, continuous on
`B(x₀, 4r) ∩ {Im z ≥ 0}` and `C¹` on `B(x₀, 4r) ∩ {Im z > 0}`, and every `z ∈ B(x₀, r)` with
`Im z > 0`, `‖g z - g x₀‖ ≤ C r^{1-2/p} ‖Dg‖_{L^p(B(x₀,4r) ∩ {Im z > 0})}`. -/
theorem enorm_sub_le_halfBall_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (x₀ r : ℝ), 0 < r → ∀ g : ℂ → E,
      ContinuousOn g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 ≤ z.im}) →
      ContDiffOn ℝ 1 g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im}) →
      ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖g z - g x₀‖ₑ ≤
        ENNReal.ofReal (C * r ^ (1 - 2 / p)) * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im})) := by
  sorry

end FiniteEnergyPlane
