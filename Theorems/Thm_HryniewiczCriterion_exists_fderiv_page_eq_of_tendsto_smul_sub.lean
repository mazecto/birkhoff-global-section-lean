import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion Filter Topology
open scoped ContDiff

/-- Rescaled limits at the boundary of a family of embedded disks. Let `f θ` be a smooth family of
maps of the plane into `ℝ⁴`, injective and immersive on the closed unit disk for `θ = θ₀`, and let
`v₀` be a point of the closed disk. Suppose `θₙ → θ₀`, `uₙ` lies in the closed disk, `vₙ` on the unit
circle, `f θₙ uₙ` and `f θₙ vₙ` both converge to `f θ₀ v₀`, `cₙ ≥ 0`, and
`cₙ • (f θₙ uₙ - f θₙ vₙ) → w`. Then `w = D(f θ₀)(v₀) a` for a vector `a` with `⟨a, v₀⟩ ≤ 0`. -/
theorem HryniewiczCriterion.exists_fderiv_page_eq_of_tendsto_smul_sub {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ℝ → Plane → R4} (hf : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2))
    {θ₀ : ℝ} {v₀ : Plane} (hinj : Set.InjOn (f θ₀) closedUnitDisk) (hv₀ : v₀ ∈ closedUnitDisk)
    (himm : Function.Injective (fderiv ℝ (f θ₀) v₀))
    {θ : ι → ℝ} {u v : ι → Plane} {c : ι → ℝ} {w : R4}
    (hθ : Tendsto θ l (𝓝 θ₀)) (hu : ∀ n, u n ∈ closedUnitDisk) (hv : ∀ n, v n ∈ unitCircle)
    (hfu : Tendsto (fun n => f (θ n) (u n)) l (𝓝 (f θ₀ v₀)))
    (hfv : Tendsto (fun n => f (θ n) (v n)) l (𝓝 (f θ₀ v₀)))
    (hc : ∀ n, 0 ≤ c n)
    (hw : Tendsto (fun n => c n • (f (θ n) (u n) - f (θ n) (v n))) l (𝓝 w)) :
    ∃ a : Plane, fderiv ℝ (f θ₀) v₀ a = w ∧ a 0 * v₀ 0 + a 1 * v₀ 1 ≤ 0 := by sorry
