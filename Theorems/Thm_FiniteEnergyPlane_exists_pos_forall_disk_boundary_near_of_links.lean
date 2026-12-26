import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Disks in the complement of an orbit that links all others (Hryniewicz (2014), § 3.3). Let `P` be a prime periodic orbit of the
strictly star-shaped level of `H` (given also as the orbit `P'` of the Hamiltonian flow) such that every periodic orbit with
another image links `P` non-trivially. For every `ε > 0` there is `δ > 0` with the following property: if a smooth disk in
`ℝ⁴ \ {0}` misses the cone over the image of `P` and its boundary loop is `δ`-close to a parametrized periodic orbit of period at
most `P.T`, then the boundary loop is `ε`-close to a parametrization of `P`. -/
theorem exists_pos_forall_disk_boundary_near_of_links (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T → ∀ c : ℝ,
        (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t : ℝ, ‖D (ccwLoop 1 t) - P.x (P.T * t + d)‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
