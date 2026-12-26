import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1995), Theorem 2.1. Let `e` be a special spanning disk, let `K` be a compact set
of parameters in the closed unit disk not containing `z₀`, and let `q₁, q₂, q₃` be three distinct points of the
unit circle. There are `ε > 0` and `M` such that every embedded `J̃`-holomorphic disk `u` whose boundary loop
`t ↦ e(c(t))` lies in `e(K)`, winds once around `e z₀`, and meets the characteristic leaves through
`q₁, q₂, q₃` at `1, i, -1` satisfies `|∇u| ≤ M` for `1 - ε < |z| < 1`. -/
theorem exists_gradNorm_le_near_boundary (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ ε > 0, ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ →
      ∀ z : ℂ, 1 - ε < ‖z‖ → ‖z‖ < 1 → gradNorm H u z ≤ M := by
  sorry

end FiniteEnergyPlane
