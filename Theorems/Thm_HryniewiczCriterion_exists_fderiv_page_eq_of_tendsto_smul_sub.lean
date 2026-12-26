import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_ContDiffAt_tendsto_smul_sub_of_injective_partial_fderiv
import Theorems.Thm_HryniewiczCriterion_exists_forall_mem_of_injOn_closedUnitDisk

section


open HryniewiczCriterion Filter Topology
open scoped ContDiff
open Filter Topology

namespace HryniewiczCriterion

private lemma bpp_tendsto_param {ι : Type*} {l : Filter ι} {f : ℝ → Plane → R4}
    (hf : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2))
    {θ₀ : ℝ} {v₀ : Plane} (hinj : Set.InjOn (f θ₀) closedUnitDisk) (hv₀ : v₀ ∈ closedUnitDisk)
    {θ : ι → ℝ} {u : ι → Plane} (hθ : Tendsto θ l (𝓝 θ₀)) (hu : ∀ n, u n ∈ closedUnitDisk)
    (hfu : Tendsto (fun n => f (θ n) (u n)) l (𝓝 (f θ₀ v₀))) : Tendsto u l (𝓝 v₀) := by
  intro U hU
  obtain ⟨η, hη, h⟩ := exists_forall_mem_of_injOn_closedUnitDisk hf.continuous hinj hv₀
    (U := Prod.snd ⁻¹' U) (continuous_snd.continuousAt hU)
  show ∀ᶠ n in l, u n ∈ U
  filter_upwards [hθ.eventually (Metric.ball_mem_nhds θ₀ hη), hfu.eventually (Metric.ball_mem_nhds _ hη)] with n h1 h2
  exact h (θ n) (u n) (by simpa [Real.dist_eq] using h1) (hu n) (by simpa [dist_eq_norm] using h2)

private theorem exists_fderiv_page_eq_of_tendsto_smul_sub_aux {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ℝ → Plane → R4} (hf : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2))
    {θ₀ : ℝ} {v₀ : Plane} (hinj : Set.InjOn (f θ₀) closedUnitDisk) (hv₀ : v₀ ∈ closedUnitDisk)
    (himm : Function.Injective (fderiv ℝ (f θ₀) v₀))
    {θ : ι → ℝ} {u v : ι → Plane} {c : ι → ℝ} {w : R4}
    (hθ : Tendsto θ l (𝓝 θ₀)) (hu : ∀ n, u n ∈ closedUnitDisk) (hv : ∀ n, v n ∈ unitCircle)
    (hfu : Tendsto (fun n => f (θ n) (u n)) l (𝓝 (f θ₀ v₀)))
    (hfv : Tendsto (fun n => f (θ n) (v n)) l (𝓝 (f θ₀ v₀)))
    (hc : ∀ n, 0 ≤ c n)
    (hw : Tendsto (fun n => c n • (f (θ n) (u n) - f (θ n) (v n))) l (𝓝 w)) :
    ∃ a : Plane, fderiv ℝ (f θ₀) v₀ a = w ∧ a 0 * v₀ 0 + a 1 * v₀ 1 ≤ 0 := by
  have hut := bpp_tendsto_param hf hinj hv₀ hθ hu hfu
  have hvt := bpp_tendsto_param hf hinj hv₀ hθ (fun n => le_of_eq (hv n)) hfv
  obtain ⟨a, ha, haw⟩ := ContDiffAt.tendsto_smul_sub_of_injective_partial_fderiv
    (f := fun z : ℝ × Plane => f z.1 z.2) (p := θ₀) (a := v₀) (hf.contDiffAt.of_le (by simp))
    himm hθ hut hvt hw
  refine ⟨a, haw, ?_⟩
  have hA := tendsto_pi_nhds.1 ha
  have hV := tendsto_pi_nhds.1 hvt
  refine le_of_tendsto (((hA 0).mul (hV 0)).add ((hA 1).mul (hV 1))) (Eventually.of_forall fun n => ?_)
  have h1 : u n 0 ^ 2 + u n 1 ^ 2 ≤ 1 := hu n
  have h2 : v n 0 ^ 2 + v n 1 ^ 2 = 1 := hv n
  have h3 : (u n 0 - v n 0) * v n 0 + (u n 1 - v n 1) * v n 1 ≤ 0 := by
    nlinarith [sq_nonneg (u n 0 - v n 0), sq_nonneg (u n 1 - v n 1)]
  have := mul_nonpos_of_nonneg_of_nonpos (hc n) h3
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linarith

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ℝ → Plane → R4} (hf : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2))
    {θ₀ : ℝ} {v₀ : Plane} (hinj : Set.InjOn (f θ₀) closedUnitDisk) (hv₀ : v₀ ∈ closedUnitDisk)
    (himm : Function.Injective (fderiv ℝ (f θ₀) v₀))
    {θ : ι → ℝ} {u v : ι → Plane} {c : ι → ℝ} {w : R4}
    (hθ : Tendsto θ l (𝓝 θ₀)) (hu : ∀ n, u n ∈ closedUnitDisk) (hv : ∀ n, v n ∈ unitCircle)
    (hfu : Tendsto (fun n => f (θ n) (u n)) l (𝓝 (f θ₀ v₀)))
    (hfv : Tendsto (fun n => f (θ n) (v n)) l (𝓝 (f θ₀ v₀)))
    (hc : ∀ n, 0 ≤ c n)
    (hw : Tendsto (fun n => c n • (f (θ n) (u n) - f (θ n) (v n))) l (𝓝 w)) :
    ∃ a : Plane, fderiv ℝ (f θ₀) v₀ a = w ∧ a 0 * v₀ 0 + a 1 * v₀ 1 ≤ 0 :=
  HryniewiczCriterion.exists_fderiv_page_eq_of_tendsto_smul_sub_aux hf hinj hv₀ himm hθ hu hv hfu hfv hc hw

end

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
    ∃ a : Plane, fderiv ℝ (f θ₀) v₀ a = w ∧ a 0 * v₀ 0 + a 1 * v₀ 1 ≤ 0 := by
  first
  | exact _root_.solution hf hinj hv₀ himm hθ hu hv hfu hfv hc hw
  | (apply _root_.solution <;> assumption)
