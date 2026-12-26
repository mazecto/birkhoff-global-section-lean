import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Gradient bound at a boundary puncture. Under the hypotheses of Hofer (1993), Theorem 32 (a finite-energy
`J̃`-holomorphic disk, smooth on the closed unit disk minus the boundary point `1`, with boundary values in
`e(K)`), the quantity `|z - 1| · |∇u(z)|` stays bounded for interior points `z` near `1`. -/
theorem exists_norm_sub_one_mul_gradNorm_le_boundary_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖z - 1‖ * gradNorm H u z ≤ C := by
  sorry

end FiniteEnergyPlane
