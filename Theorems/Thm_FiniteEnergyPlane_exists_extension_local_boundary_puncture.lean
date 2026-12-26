import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 32, near a single boundary point. Let `e` embed a disk of radius `ρ > 1`
into `S` and let `K ⊆ ball 0 ρ` be a compact set of parameters at which the characteristic field of
`e` does not vanish. Let `z* = e^{2πi t₀}` and `r > 0`, and let `v` be smooth and nonvanishing on the
closed unit disk within distance `r` of `z*`, minus `z*`, `J̃`-holomorphic with finite energy on the
open disk within distance `r` of `z*`, and mapping the unit circle within distance `r` of `z*`, minus
`z*`, into `e(K)`. Then for some `0 < s < r`, `v` agrees off `z*` with a map that is smooth on the
closed unit disk within distance `s` of `z*`. -/
theorem exists_extension_local_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (t₀ r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z := by
  sorry

end FiniteEnergyPlane
