import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Wendl, Theorem 3.7.1 (3): the winding number of the eigenfunctions of `A = -J₀ ∂ₜ - S∞` is a
nondecreasing function of the eigenvalue. -/
theorem hasLoopEigenWind_mono (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) {μ₁ μ₂ : ℝ} {k₁ k₂ : ℤ}
    (h₁ : HasLoopEigenWind Sinf μ₁ k₁) (h₂ : HasLoopEigenWind Sinf μ₂ k₂) (hμ : μ₁ < μ₂) :
    k₁ ≤ k₂ := by
  sorry

end FiniteEnergyPlane
