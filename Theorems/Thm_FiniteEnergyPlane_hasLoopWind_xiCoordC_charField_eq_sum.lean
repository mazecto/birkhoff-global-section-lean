import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `e` be an embedded disk in `S` whose characteristic field `V` has no zero on the unit circle and only
nondegenerate zeros, the points of `Z`, in the closed unit disk. Along the unit circle the characteristic direction
`De(z) V(z)`, read in the global frame of `ξ`, has winding number `∑ sign(tr DV) sign(det DV)`, the sum over `Z`. -/
theorem hasLoopWind_xiCoordC_charField_eq_sum (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0) (Z : Finset ℂ)
    (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) (hdet : ∀ z ∈ Z, charDet e z ≠ 0) :
    HasLoopWind (fun t => xiCoordC H (e (ccwLoop 1 t))
        (fderiv ℝ e (ccwLoop 1 t) (charField e (ccwLoop 1 t))))
      (∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
        ((SignType.sign (charDet e z) : SignType) : ℤ)) := by
  sorry

end FiniteEnergyPlane
