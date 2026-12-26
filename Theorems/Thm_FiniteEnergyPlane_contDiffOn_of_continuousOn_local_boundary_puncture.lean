import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Smoothness at a filled boundary puncture, local form. Let `e` embed a disk of radius `ρ > 1` into `S`, let `K ⊆ ball 0 ρ` be a compact set of parameters at
which the characteristic field of `e` does not vanish, and let `r > 0`. Let `u` be smooth and nonvanishing on
`(D ∩ B_r(1)) \ {1}` (`D` the closed unit disk), `J̃`-holomorphic with finite Hofer energy on the open disk
within distance `r` of `1`, and mapping the unit circle within distance `r` of `1`, minus `1`, into `e(K)`.
Here `u` is moreover continuous on `D ∩ B_r(1)` and maps the whole arc `∂D ∩ B_r(1)` into `e(K)`. Assume moreover that `|z - 1| · |∇u(z)|` is bounded for interior `z` near `1`.
Then `u` is smooth on `D ∩ B_s(1)` for some `s > 0`. -/
theorem contDiffOn_of_continuousOn_local_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, u z ∈ e '' K)
    (huc : ContinuousOn u (closedBall 0 1 ∩ ball 1 r))
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ u (closedBall 0 1 ∩ ball 1 s) := by
  sorry

end FiniteEnergyPlane
