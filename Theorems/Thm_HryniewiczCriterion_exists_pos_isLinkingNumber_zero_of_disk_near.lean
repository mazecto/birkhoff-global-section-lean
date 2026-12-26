import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- Loops close to the boundary of a disk in the complement of a loop. Let `β` be a `C²` loop in `ℝ⁴ \ {0}` whose radial projection
to `S³` misses the `C²` loop `γ`. There is `δ > 0` such that `β / |β|` and `γ` have linking number `0` as soon as some `C²` disk in
`ℝ⁴ \ {0}`, whose radial projection misses `γ`, has boundary loop `δ`-close to `β`. -/
theorem exists_pos_isLinkingNumber_zero_of_disk_near (β γ : ℝ → R4)
    (hβ : ContDiff ℝ 2 β) (hγ : ContDiff ℝ 2 γ) (hβper : ∀ s, β (s + 1) = β s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hβ0 : ∀ s, β s ≠ 0) (hγunit : ∀ t, euclidNorm (γ t) = 1) (hne : ∀ s t, radialNormalize (β s) ≠ γ t) :
    ∃ δ > 0, ∀ E : Plane → R4, ContDiff ℝ 2 E →
      (∀ v ∈ closedUnitDisk, E v ≠ 0 ∧ ∀ t, radialNormalize (E v) ≠ γ t) →
      (∀ s, ‖E (circlePoint s) - β s‖ ≤ δ) →
      IsLinkingNumber (fun s => radialNormalize (β s)) γ 0 := by
  sorry

end HryniewiczCriterion
