import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrizing an embedded `J̃`-holomorphic disk by a holomorphic automorphism of the unit disk.
Let `S = H⁻¹(1)` be strictly star-shaped and `J` a compatible complex structure on `ξ`. Let `w` be an embedded `J̃`-holomorphic disk whose boundary loop lies in `e(A)` and winds once around
`e z₀`, and let `φ(z) = e^{iα} (z - a) / (1 - ā z)` with `|a| < 1` and `α` real. Then `w ∘ φ` is again
such a disk, and it has the same image of the closed unit disk. -/
theorem isEmbeddedHoloDisk_comp_mobius_of_compatible (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1)
    (z₀ : ℂ) (A : Set ℂ) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) (a : ℂ)
    (ha : ‖a‖ < 1) (α : ℝ) :
    IsEmbeddedHoloDisk H J e z₀ A
        (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ∧
      (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ''
          closedBall 0 1 = w '' closedBall 0 1 := by
  sorry

end FiniteEnergyPlane
