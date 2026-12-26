import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.finite_transverse_disk_crossings (E : Plane → R4) (U : Set Plane) (hU : IsOpen U) (hDU : closedUnitDisk ⊆ U)
    (hE : ContDiffOn ℝ 1 E U)
    (γ : ℝ → R4) (hγ : ContDiff ℝ 1 γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (htr : ∀ t, ∀ v ∈ closedUnitDisk, E v = γ t →
      Matrix.det (Matrix.of ![γ t, deriv γ t,
        fderiv ℝ E v (Pi.single 0 1), fderiv ℝ E v (Pi.single 1 1)]) ≠ 0) :
    {v : Plane | v ∈ closedUnitDisk ∧ ∃ t, E v = γ t}.Finite := by sorry
