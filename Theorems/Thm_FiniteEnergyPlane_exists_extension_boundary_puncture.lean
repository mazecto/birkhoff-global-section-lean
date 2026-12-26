import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 32. Let `e` embed a disk into `S` and let `K` be a compact set of parameters on
which the characteristic field of `e` has no zero. Let `u` be smooth on the closed unit disk minus the
boundary point `1`, avoiding `0`, `J̃`-holomorphic with finite Hofer energy in the interior, with
`u(∂D \ {1}) ⊂ e(K)`. Then `u` extends to a smooth map on the closed unit disk. -/
theorem exists_extension_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 1 → v z = u z := by
  sorry

end FiniteEnergyPlane
