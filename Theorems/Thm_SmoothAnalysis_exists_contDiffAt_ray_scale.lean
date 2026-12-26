import Mathlib
import Theorems.Thm_SmoothAnalysis_contDiffAt_of_implicit_eq

section


open Filter Topology
open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_inv
section
open Set Filter Topology
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem contDiffAt_of_implicit {Ψ : E → E} {g k : G → E} {y : G} (hΨ : ContDiffAt ℝ ∞ Ψ (g y))
    (hinj : ∀ v, fderiv ℝ Ψ (g y) v = 0 → v = 0) (hg : ContinuousAt g y) (hk : ContDiffAt ℝ ∞ k y)
    (h : ∀ᶠ z in 𝓝 y, Ψ (g z) = k z) : ContDiffAt ℝ ∞ g y := SmoothAnalysis.contDiffAt_of_implicit_eq hΨ hinj hg hk h

/-- **Smooth rays.** Let `K` be a compact set that meets every open ray from the origin exactly once, and on which a smooth function `H`
vanishes with nonzero radial derivative. Then the scaling factor onto `K` is smooth away from the origin. -/
private theorem exists_smooth_scale {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∉ K) {H : E → ℝ} (hH : ∀ s ∈ K, ContDiffAt ℝ ∞ H s)
    (hz : ∀ s ∈ K, H s = 0) (hr : ∀ s ∈ K, fderiv ℝ H s s ≠ 0) (hex : ∀ y : E, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • y ∈ K)
    (huniq : ∀ (y : E) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t) :
    ∃ l : E → ℝ, (∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y) ∧ ∀ s ∈ K, l s = 1 := by
  classical
  choose! l l0 lK using hex
  refine ⟨l, fun y hy => ⟨l0 y hy, lK y hy, ?_⟩, fun s hs => ?_⟩
  swap
  · have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
    exact huniq s _ _ hs0 (l0 s hs0) one_pos (lK s hs0) (by rwa [one_smul])
  -- continuity
  have hc : ContinuousAt l y := by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (lK y hy))
    have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hbd : ∀ᶠ z in 𝓝 y, l z ∈ Icc 0 (M / (‖y‖ / 2)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hny))] with z hz2
      have hz0 : z ≠ 0 := norm_pos_iff.1 ((half_pos hny).trans hz2)
      have h1 := hM _ (lK z hz0)
      rw [norm_smul, Real.norm_of_nonneg (l0 z hz0).le] at h1
      refine ⟨(l0 z hz0).le, ?_⟩
      rw [le_div_iff₀ (half_pos hny)]
      exact (mul_le_mul_of_nonneg_left hz2.le (l0 z hz0).le).trans h1
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbd fun r hrI hcl => ?_
    have hmem : r • y ∈ K := by
      have h2 : MapClusterPt (r • y) (𝓝 y) fun z => l z • z := by
        have h3 : MapClusterPt (y, r) (𝓝 y) fun z => (z, l z) := by
          rw [mapClusterPt_iff_ultrafilter] at hcl ⊢
          obtain ⟨U, hU, hU2⟩ := hcl
          exact ⟨U, hU, (tendsto_id'.2 hU).prodMk_nhds hU2⟩
        exact h3.continuousAt_comp (f := fun q : E × ℝ => q.2 • q.1) (by fun_prop)
      refine hK.isClosed.mem_of_mapClusterPt h2 ?_
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz2 using lK z hz2
    have hr0 : r ≠ 0 := fun h => h0 (by rw [h, zero_smul] at hmem; exact hmem)
    exact huniq y _ _ hy (lt_of_le_of_ne hrI.1 hr0.symm) (l0 y hy) hmem (lK y hy)
  -- smoothness
  have hsm : ContDiffAt ℝ ∞ (fun q : E × ℝ => (q.1, H (q.2 • q.1))) (y, l y) := by
    refine contDiffAt_fst.prodMk ?_
    exact ContDiffAt.comp (y, l y) (g := H) (hH _ (lK y hy)) (contDiffAt_snd.smul contDiffAt_fst)
  have key := contDiffAt_of_implicit (Ψ := fun q : E × ℝ => (q.1, H (q.2 • q.1))) (g := fun z => (z, l z)) (k := fun z => (z, (0 : ℝ))) (y := y)
    hsm (fun v hv => ?_) (continuousAt_id.prodMk hc) (contDiffAt_id.prodMk contDiffAt_const) ?_
  · exact key.snd
  · have hHd := ((hH _ (lK y hy)).differentiableAt (by simp)).hasFDerivAt
    have hsc : HasFDerivAt (fun q : E × ℝ => q.2 • q.1) (l y • ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight y) (y, l y) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (y, l y))).smul (hasFDerivAt_fst (𝕜 := ℝ) (p := (y, l y)))
    have hd : HasFDerivAt (fun q : E × ℝ => (q.1, H (q.2 • q.1))) ((ContinuousLinearMap.fst ℝ E ℝ).prod
        ((fderiv ℝ H (l y • y)).comp (l y • ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight y))) (y, l y) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (y, l y) (g := H) hHd hsc)
    rw [hd.fderiv] at hv
    obtain ⟨v1, v2⟩ := v
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hv
    obtain ⟨rfl, h2⟩ := hv
    rw [smul_zero, zero_add, map_smul, smul_eq_mul] at h2
    have h3 : fderiv ℝ H (l y • y) y ≠ 0 := fun h => hr _ (lK y hy) (by rw [map_smul, h, smul_zero])
    rw [(mul_eq_zero.1 h2).resolve_right h3]; rfl
  · filter_upwards [isOpen_ne.mem_nhds hy] with z hz2
    simp only [hz _ (lK z hz2)]

end

end BirkhoffGlobalSection.LaunchBound

namespace SmoothAnalysis
end SmoothAnalysis

open SmoothAnalysis

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∉ K) {H : E → ℝ} (hH : ∀ s ∈ K, ContDiffAt ℝ ∞ H s)
    (hz : ∀ s ∈ K, H s = 0) (hr : ∀ s ∈ K, fderiv ℝ H s s ≠ 0) (hex : ∀ y : E, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • y ∈ K)
    (huniq : ∀ (y : E) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t) :
    ∃ l : E → ℝ, (∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y) ∧ ∀ s ∈ K, l s = 1 :=
  BirkhoffGlobalSection.LaunchBound.exists_smooth_scale hK h0 hH hz hr hex huniq

end

open Filter Topology
open scoped ContDiff

namespace SmoothAnalysis

/-- If a compact set `K` meets every open ray from the origin exactly once, and a function `H`, smooth near `K`, vanishes on `K` with nonzero
radial derivative, then the scaling factor onto `K` is smooth away from the origin. -/
theorem exists_contDiffAt_ray_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∉ K) {H : E → ℝ} (hH : ∀ s ∈ K, ContDiffAt ℝ ∞ H s)
    (hz : ∀ s ∈ K, H s = 0) (hr : ∀ s ∈ K, fderiv ℝ H s s ≠ 0) (hex : ∀ y : E, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • y ∈ K)
    (huniq : ∀ (y : E) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t) :
    ∃ l : E → ℝ, (∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y) ∧ ∀ s ∈ K, l s = 1 := by
  first
  | exact _root_.solution hK h0 hH hz hr hex huniq
  | (apply _root_.solution <;> assumption)

end SmoothAnalysis
