import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), (3.2). Let `P` be a prime periodic orbit with self-linking number
`n`, and let `e` be a spanning disk of its image whose zeros in the closed unit disk are nondegenerate. Then
`n` is minus the sum over the zeros of the sign of the zero times its index. -/
theorem selfLinking_eq_neg_sum_sign (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (n : ℤ) (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P n) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ →
    ∀ Z : Finset ℂ, (Z : Set ℂ) ⊆ closedBall 0 1 →
    (∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) → (∀ z ∈ Z, charDet e z ≠ 0) →
    n = -∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
      ((SignType.sign (charDet e z) : SignType) : ℤ) := by
  sorry

end FiniteEnergyPlane
