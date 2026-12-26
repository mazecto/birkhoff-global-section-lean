import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_GlobalSection

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `P = (x, T)` be a prime periodic Reeb orbit on a strictly star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴`, and
let `e : ℂ → S \ x(ℝ)` be a properly embedded plane transverse to the Reeb field which all Reeb
trajectories off `P` meet in forward and backward time. Suppose given a circle-valued phase function
`F` on `S \ x(ℝ)`, locally `exp (2πi g)` with `g` smooth and increasing along the Reeb field, with
`F = 1` exactly on `e(ℂ)`, and smooth collar coordinates `C (θ, t, r)` around `P` in which
`F = exp (2πiθ)` and the plane is `θ = 0`, parametrized as `C (0, t, r) = e (r^κ exp (2πit))` with
`κ < 0`. Then `P` is the binding of a smooth open book by closed disks: there is a smooth
`1`-periodic family `page θ` of smoothly embedded closed disks in `S`, all with boundary
`t ↦ x(Tt)`, whose interiors are transverse to the Hamiltonian vector field and foliate the
complement of `x(ℝ)` in `S`, and `(θ, u) ↦ page θ u` has injective derivative over the open disk.
Here `R` is a prime periodic Hamiltonian orbit with the same image as `P`. -/
theorem exists_transverse_disk_openBook_of_global_section (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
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
  sorry

end FiniteEnergyPlane
