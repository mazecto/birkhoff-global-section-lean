import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.exists_fderiv_page_eq_hamiltonianVectorField (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H)
    (page : ℝ → Plane → R4) (hsm : ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2))
    (hpS : ∀ θ, page θ '' closedUnitDisk ⊆ energySurface H)
    (htr : ∀ θ, ∀ u ∈ openUnitDisk,
      hamiltonianVectorField H (page θ u) ∉ Set.range (fderiv ℝ (page θ) u))
    (hreg : ∀ θ : ℝ, ∀ u ∈ openUnitDisk,
      Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u)))
    {θ₀ : ℝ} {v₀ : Plane} (hv₀ : v₀ ∈ openUnitDisk) :
    ∃ w : ℝ × Plane, fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ₀, v₀) w =
      hamiltonianVectorField H (page θ₀ v₀) ∧ w.1 ≠ 0 := by sorry
