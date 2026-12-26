import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Smoothness at a continuous boundary puncture. Let `v` be continuous on the closed unit disk, smooth on it
away from the boundary point `1`, nonvanishing there, `J̃`-holomorphic with finite Hofer energy on the open
disk, with `v(z) ∈ e(K)` for every `|z| = 1`, and with `|z - 1| · |∇v(z)|` bounded for interior points `z`
near `1`. Then `v` is smooth on the whole closed unit disk. -/
theorem contDiffOn_closedBall_of_continuousOn_boundary_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (hvc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ {1}))
    (hv₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v)
    (hE : energy H (ball 0 1) v < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H v z ≤ C) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
