import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion
open scoped ContDiff Topology

theorem HryniewiczCriterion.exists_local_page_branch (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (page : ℝ → Plane → R4) (hsm : ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2))
    (hDS : ∀ θ, page θ '' closedUnitDisk ⊆ energySurface H)
    (htr : ∀ θ, ∀ u ∈ openUnitDisk,
      hamiltonianVectorField H (page θ u) ∉ Set.range (fderiv ℝ (page θ) u))
    (hreg : ∀ θ : ℝ, ∀ u ∈ openUnitDisk,
      Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u)))
    (y : ℝ → R4) (hy : IsTrajectory H y) (t₀ θ₀ : ℝ) (u₀ : Plane) (hu₀ : u₀ ∈ openUnitDisk)
    (h0 : page θ₀ u₀ = y t₀) :
    ∃ (θ : ℝ → ℝ) (u : ℝ → Plane) (c : ℝ), c ≠ 0 ∧ HasDerivAt θ c t₀ ∧ θ t₀ = θ₀ ∧
      ∀ᶠ t in 𝓝 t₀, u t ∈ openUnitDisk ∧ page (θ t) (u t) = y t := by sorry
