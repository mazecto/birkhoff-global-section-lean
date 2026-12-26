import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u₀, vₖ : ℂ → V 1` be `C¹` with `vₖ → u₀` and `Dvₖ → Du₀` uniformly on the closed unit
disc. Put `hₖ(s, z, t) = e^{2s} (vₖ(z) - u₀(z))`. Then every `hₖ` is differentiable,
`hₖ(0, 0, t₀) → 0`, and `Dhₖ → 0` uniformly on the unit ball around `(0, 0, t₀)`. -/
theorem tendstoUniformlyOn_fderiv_exp_smul_sub_of_tendstoUniformlyOn (u₀ : ℂ → V 1)
    (hu₀ : ContDiff ℝ 1 u₀) (v : ℕ → ℂ → V 1) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (h0u : TendstoUniformlyOn v u₀ atTop (closedBall 0 1))
    (h1u : TendstoUniformlyOn (fun k => fderiv ℝ (v k)) (fderiv ℝ u₀) atTop (closedBall 0 1))
    (t₀ : ℝ) :
    (∀ k, ∀ q : ℝ × ℂ × ℝ, DifferentiableAt ℝ
      (fun q : ℝ × ℂ × ℝ => Real.exp (2 * q.1) • (v k q.2.1 - u₀ q.2.1)) q) ∧
    Tendsto (fun k => Real.exp (2 * (0 : ℝ)) • (v k (0 : ℂ) - u₀ 0)) atTop (𝓝 0) ∧
    TendstoUniformlyOn (fun k q => fderiv ℝ
      (fun q : ℝ × ℂ × ℝ => Real.exp (2 * q.1) • (v k q.2.1 - u₀ q.2.1)) q) 0 atTop
      (ball ((0 : ℝ), (0 : ℂ), t₀) 1) := by
  sorry

end FiniteEnergyPlane
