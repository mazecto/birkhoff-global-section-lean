import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Theorems.Thm_FiniteEnergyPlane_exists_global_section_with_standard_collar
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_disk_openBook_of_global_section

section


set_option autoImplicit false

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem exists_global_section_with_standard_collar_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U) :
    ∃ (e : ℂ → V 1) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ),
      (ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
        (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
        (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
        ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
          (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) ∧
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      κ < 0 ∧
      0 < ε ∧
      ContDiff ℝ ∞ C ∧
      (∀ p, H (C p) = 1) ∧
      (∀ θ t r, C (θ + 1, t, r) = C (θ, t, r)) ∧
      (∀ θ t r, C (θ, t + 1, r) = C (θ, t, r)) ∧
      (∀ θ t, C (θ, t, 0) = P.x (P.T * t)) ∧
      (∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x) ∧
      (∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))) ∧
      (∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m) ∧
      (∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r))) ∧
      (∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r))) ∧
      (∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r)) := by
  exact exists_global_section_with_standard_collar H hH J hJ P hP hcz hnd l hl U hU

private theorem exists_transverse_disk_openBook_of_global_section_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e)
    (F : V 1 → ℂ)
    (hF : ∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y))
    (hFe : ∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e))
    (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ)
    (hκ : κ < 0)
    (hε : 0 < ε)
    (hC : ContDiff ℝ ∞ C)
    (hCl : ∀ p, H (C p) = 1)
    (hCθ : ∀ θ t r, C (θ + 1, t, r) = C (θ, t, r))
    (hCt : ∀ θ t r, C (θ, t + 1, r) = C (θ, t, r))
    (hC0 : ∀ θ t, C (θ, t, 0) = P.x (P.T * t))
    (hCP : ∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x)
    (hCF : ∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (hCe : ∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)))
    (hCi : ∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m)
    (hCd : ∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r)))
    (hCd0 : ∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r)))
    (hCn : ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r))
    (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hR : R.IsPrime)
    (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) :
    ∃ page : ℝ → HryniewiczCriterion.Plane → HryniewiczCriterion.R4,
      ContDiff ℝ ∞ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆
        HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        HryniewiczCriterion.hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉
          Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × HryniewiczCriterion.Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧
          page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) (θ, u))) := by
  exact exists_transverse_disk_openBook_of_global_section H hH P hP e he hmem hinj himm hprop hret F hF hFe C κ ε hκ hε hC hCl hCθ hCt hC0 hCP hCF hCe hCi hCd hCd0 hCn R hR hrange

private theorem exists_transverse_disk_openBook_of_isPlaneOpenBook_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U)
    (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hR : R.IsPrime)
    (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) :
    ∃ page : ℝ → HryniewiczCriterion.Plane → HryniewiczCriterion.R4,
      ContDiff ℝ ∞ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆
        HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        HryniewiczCriterion.hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉
          Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × HryniewiczCriterion.Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧
          page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) (θ, u))) := by
  obtain ⟨e, F, C, κ, ε, ⟨a1, a2, a3, a4, a5, a6⟩, hF, hFe, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ :=
    exists_global_section_with_standard_collar_aux H hH J hJ P hP hcz hnd l hl U hU
  exact exists_transverse_disk_openBook_of_global_section_aux H hH P hP e a1 a2 a3 a4 a5 a6 F hF hFe C κ ε b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
    R hR hrange

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff
open HryniewiczCriterion (R4 Plane)

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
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
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))) :=
  exists_transverse_disk_openBook_of_isPlaneOpenBook_aux H hH J hJ P hP hcz hnd l hl U hU R hR hrange

end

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
  first
  | exact _root_.solution H hH J hJ P hP hcz hnd l hl U hU R hR hrange
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
