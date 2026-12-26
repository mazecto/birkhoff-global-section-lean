import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Wendl, Theorem 3.7.1 (1)–(2), after Hofer–Wysocki–Zehnder: for a smooth loop `S∞` of symmetric
`2 × 2` matrices, every eigenfunction of `A = -J₀ ∂ₜ - S∞` vanishes nowhere, and all eigenfunctions
of one eigenvalue have the same winding number. -/
theorem isLoopEigen_ne_zero_hasLoopEigenWind (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (μ : ℝ)
    (e : ℝ → CauchyRiemannIndex.Vec 1) (he : IsLoopEigen Sinf μ e) :
    (∀ t : ℝ, e t ≠ 0) ∧ ∃ k : ℤ, HasLoopEigenWind Sinf μ k := by
  sorry

end FiniteEnergyPlane
