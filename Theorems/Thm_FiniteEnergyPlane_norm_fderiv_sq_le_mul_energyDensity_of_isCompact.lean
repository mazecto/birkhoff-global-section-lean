import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Over a compact part of the symplectization, Hofer's energy integrand dominates the Euclidean
Dirichlet integrand of a `J̃`-holomorphic map. Let `K ⊆ ℝ^{2n+2}` be compact with `0 ∉ K` and
`c₀ > 0`. There is `C ≥ 0` such that for every map `u : ℂ → ℝ^{2n+2}` that is differentiable at
`z`, satisfies `∂̄_{J̃} u(z) = 0` and `u(z) ∈ K`, and every `φ : ℝ → ℝ` with `φ'(a(u(z))) ≥ c₀`
and `φ(a(u(z))) ≥ c₀`, one has `‖Du(z)‖² ≤ C · energyDensity H φ u z`. -/
theorem norm_fderiv_sq_le_mul_energyDensity_of_isCompact {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (K : Set (V n)) (hK : IsCompact K) (hK0 : (0 : V n) ∉ K)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℂ → V n) (z : ℂ) (φ : ℝ → ℝ), DifferentiableAt ℝ u z →
      JHolomorphic.dbarJ (Jtilde H J) u z = 0 → u z ∈ K →
      c₀ ≤ deriv φ (aCoord H (u z)) → c₀ ≤ φ (aCoord H (u z)) →
      ‖fderiv ℝ u z‖ ^ 2 ≤ C * energyDensity H φ u z := by
  sorry

end FiniteEnergyPlane
