import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Periodic orbits link the asymptotic orbit of an embedded fast plane. Let `P` be a prime periodic Reeb orbit on a strictly star-shaped
level in `ℝ⁴` such that every periodic orbit of period at most `P.T` is nondegenerate with Conley–Zehnder index at least `3`, and suppose
that there is an embedded fast finite-energy plane asymptotic to `P`. Then the image of `P` is not the whole level, and `P`, as a prime periodic
orbit `P'` of the Hamiltonian flow, has nonzero linking number with every periodic orbit, of any period, that has another image. -/
theorem linksNontrivially_of_embedded_fastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∃ P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), P'.IsPrime ∧
      Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)) ∧
      (∃ p ∈ energySurface H, p ∉ Set.range P.x) ∧
      ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
        HryniewiczCriterion.LinksNontrivially P' R := by
  sorry

end FiniteEnergyPlane
