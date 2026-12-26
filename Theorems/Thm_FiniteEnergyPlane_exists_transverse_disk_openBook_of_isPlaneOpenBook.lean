import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_GlobalSection

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff
open HryniewiczCriterion (R4 Plane)

/-- Let `P` be a prime periodic Reeb orbit of Conley–Zehnder index at least `3` on a strictly
star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴`, such that every periodic orbit of period at most `P.T` is
nondegenerate. If `P` is the binding of an open book by planes in the sense of `IsPlaneOpenBook`
with `l ≥ 1`, then it is the binding of a `C^∞` open book by closed disks: there is a smooth
`1`-periodic family `page θ` of smoothly embedded closed disks in `S`, all with boundary
`t ↦ x(Tt)`, whose interiors are transverse to the Hamiltonian vector field and foliate the
complement of `x(ℝ)` in `S`, and `(θ, u) ↦ page θ u` has injective derivative over the open disk.
Here `R` is the orbit `P` as a periodic Hamiltonian orbit. -/
theorem exists_transverse_disk_openBook_of_isPlaneOpenBook (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U)
    (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hR : R.IsPrime)
    (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) :
    ∃ page : ℝ → Plane → R4,
      ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆
        HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        HryniewiczCriterion.hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉
          Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧
          page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))) := by
  sorry

end FiniteEnergyPlane
