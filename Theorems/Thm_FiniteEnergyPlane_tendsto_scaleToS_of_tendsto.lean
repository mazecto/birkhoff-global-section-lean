import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem nbla_ne_zero {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : x ≠ 0 := by
  intro h0
  have := hH.2.2 x hx
  rw [h0, map_zero] at this
  exact lt_irrefl _ this

private theorem nbla_scale {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private theorem nbla_smooth {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => Real.exp (-2 * aCoord H z)) y :=
    (contDiffAt_const.mul (contDiffAt_aCoord_proj H hH y hy).1).exp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  rw [aCoord, show -2 * (-Real.log (scaleToS H z) / 2) = Real.log (scaleToS H z) by ring,
    Real.exp_log (nbla_scale H hH z hz).1]

/-- Joint limits of values and derivatives from local uniform convergence of the jets. -/
private theorem nbla_joint {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) (Hs : ℕ → V n → ℝ) (m : ℕ)
    (hconv : ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    {ι : Type*} (L : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ L atTop) (Y : ι → V n) (x : V n)
    (hY : Tendsto Y L (𝓝 x)) :
    Tendsto (fun p => iteratedFDeriv ℝ m (Hs (κ p)) (Y p)) L (𝓝 (iteratedFDeriv ℝ m H x)) := by
  refine tendsto_comp_of_locally_uniform_limit
    (F := fun p => iteratedFDeriv ℝ m (Hs (κ p))) (f := iteratedFDeriv ℝ m H)
    (hH.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousAt hY ?_
  intro u hu
  exact ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    hκ.eventually (hconv _ (isCompact_closedBall x 1) u hu)⟩

private theorem nbla_joint0 {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) (Hs : ℕ → V n → ℝ)
    (hconv : ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ 0 (Hs k)) (iteratedFDeriv ℝ 0 H) atTop K)
    {ι : Type*} (L : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ L atTop) (Y : ι → V n) (x : V n)
    (hY : Tendsto Y L (𝓝 x)) :
    Tendsto (fun p => Hs (κ p) (Y p)) L (𝓝 (H x)) := by
  have h := nbla_joint H hH Hs 0 hconv L κ hκ Y x hY
  have h2 := ((continuousMultilinearCurryFin0 ℝ (V n) ℝ).continuous.tendsto _).comp h
  simpa [Function.comp_def] using h2

private theorem nbla_joint1 {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) (Hs : ℕ → V n → ℝ)
    (hconv : ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ 1 (Hs k)) (iteratedFDeriv ℝ 1 H) atTop K)
    {ι : Type*} (L : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ L atTop) (Y : ι → V n) (x : V n)
    (hY : Tendsto Y L (𝓝 x)) :
    Tendsto (fun p => fderiv ℝ (Hs (κ p)) (Y p)) L (𝓝 (fderiv ℝ H x)) := by
  have h := nbla_joint H hH Hs 1 hconv L κ hκ Y x hY
  have h2 := ((continuousMultilinearCurryFin1 ℝ (V n) ℝ).continuous.tendsto _).comp h
  have key : ∀ (f : V n → ℝ) (y : V n),
      continuousMultilinearCurryFin1 ℝ (V n) ℝ (iteratedFDeriv ℝ 1 f y) = fderiv ℝ f y := by
    intro f y
    ext v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  simpa only [Function.comp_def, key] using h2

private theorem nbla_main {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m ≤ 1, ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (x : V n) (hx : x ∈ energySurface H) :
    Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 1) ∧
    Tendsto (fun p : ℕ × V n => fderiv ℝ (scaleToS (Hs p.1)) p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (-(fderiv ℝ H x x)⁻¹ • fderiv ℝ H x)) := by
  have hx1 : H x = 1 := hx
  have hx0 := nbla_ne_zero H hH x hx1
  have hpos := hH.2.2 x hx1
  have hfst : Tendsto (Prod.fst : ℕ × V n → ℕ) (atTop ×ˢ 𝓝 x) atTop := tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × V n → V n) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hne : ∀ᶠ p : ℕ × V n in atTop ×ˢ 𝓝 x, p.2 ≠ 0 := hsnd.eventually_ne hx0
  -- the sign of `H - 1` along the ray
  have hray : HasDerivAt (fun t : ℝ => H (t • x)) (fderiv ℝ H x x) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h2 : HasFDerivAt H (fderiv ℝ H x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (hH.1.differentiable (by simp) x).hasFDerivAt
    exact h2.comp_hasDerivAt 1 h1
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hray).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hsl
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsl
  have hlim : Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set s := min (min (δ / 2) (1 / 2)) (ε / 2) with hs
    have hs0 : 0 < s := by positivity
    have hsδ : s < δ := by
      have : s ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hs1 : s ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hsε : s ≤ ε / 2 := min_le_right _ _
    have hup : 1 < H ((1 + s) • x) := by
      have h := hδs (y := 1 + s) (by simp [Real.dist_eq, abs_of_pos hs0, hsδ])
        (by simp [hs0.ne'])
      rw [slope_def_field, one_smul, hx1, add_sub_cancel_left] at h
      have := (div_pos_iff_of_pos_right hs0).1 h
      linarith
    have hdn : H ((1 - s) • x) < 1 := by
      have h := hδs (y := 1 - s) (by simp [Real.dist_eq, abs_of_pos hs0, hsδ])
        (by simp [hs0.ne'])
      rw [slope_def_field, one_smul, hx1, show 1 - s - 1 = -s by ring, div_neg, ← neg_div] at h
      have := (div_pos_iff_of_pos_right hs0).1 h
      linarith
    have hU := (nbla_joint0 H hH.1 Hs (hconv 0 (by norm_num)) _ Prod.fst hfst
      (fun p : ℕ × V n => (1 + s) • p.2) _ (hsnd.const_smul (1 + s))).eventually (lt_mem_nhds hup)
    have hD := (nbla_joint0 H hH.1 Hs (hconv 0 (by norm_num)) _ Prod.fst hfst
      (fun p : ℕ × V n => (1 - s) • p.2) _ (hsnd.const_smul (1 - s))).eventually (gt_mem_nhds hdn)
    filter_upwards [hU, hD, hne] with p h1 h2 h3
    have hc : ContinuousOn (fun t : ℝ => Hs p.1 (t • p.2)) (Set.Icc (1 - s) (1 + s)) :=
      ((hHs p.1).1.continuous.comp (continuous_id.smul continuous_const)).continuousOn
    obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc (by linarith) hc ⟨h2.le, h1.le⟩
    have hst : scaleToS (Hs p.1) p.2 = t :=
      ((hHs p.1).2.1 p.2 h3).unique (nbla_scale _ (hHs p.1) p.2 h3)
        ⟨by linarith [ht.1], ht1⟩
    rw [hst, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨hlim, ?_⟩
  have hY : Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2 • p.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
    simpa using hlim.smul hsnd
  have hF := nbla_joint1 H hH.1 Hs (hconv 1 le_rfl) _ Prod.fst hfst _ _ hY
  have hFx : Tendsto (fun p : ℕ × V n =>
      fderiv ℝ (Hs p.1) (scaleToS (Hs p.1) p.2 • p.2) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ H x x)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V n) (F := ℝ)).continuous.tendsto
      (fderiv ℝ H x, x) |>.comp (hF.prodMk_nhds hsnd)
  have hfin := ((hlim.neg.mul (hFx.inv₀ hpos.ne')).smul hF)
  rw [neg_one_mul] at hfin
  refine hfin.congr' ?_
  filter_upwards [hne] with p hp
  obtain ⟨h1, h2⟩ := nbla_scale _ (hHs p.1) p.2 hp
  have hd : HasFDerivAt (scaleToS (Hs p.1)) (fderiv ℝ (scaleToS (Hs p.1)) p.2) p.2 :=
    ((nbla_smooth _ (hHs p.1) p.2 hp).differentiableAt (by simp)).hasFDerivAt
  set s := scaleToS (Hs p.1) p.2 with hs
  have hHd : HasFDerivAt (Hs p.1) (fderiv ℝ (Hs p.1) (s • p.2)) (s • p.2) :=
    ((hHs p.1).1.differentiable (by simp) _).hasFDerivAt
  have hsm : HasFDerivAt (fun y => scaleToS (Hs p.1) y • y) (s • ContinuousLinearMap.id ℝ (V n) +
      (fderiv ℝ (scaleToS (Hs p.1)) p.2).smulRight p.2) p.2 := hd.smul (hasFDerivAt_id p.2)
  have hcomp := HasFDerivAt.comp (g := Hs p.1)
    (f := fun y => scaleToS (Hs p.1) y • y) p.2 hHd hsm
  have hconst : (Hs p.1 ∘ fun y => scaleToS (Hs p.1) y • y) =ᶠ[𝓝 p.2] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hp] with y hy
    exact (nbla_scale _ (hHs p.1) y hy).2
  have h0 := hcomp.unique ((hasFDerivAt_const (1 : ℝ) p.2).congr_of_eventuallyEq hconst)
  have hq : 0 < fderiv ℝ (Hs p.1) (s • p.2) p.2 := by
    have h := (hHs p.1).2.2 _ h2
    rw [map_smul, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left h1).1 h
  ext v
  have h3 := DFunLike.congr_fun h0 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    smul_eq_mul, ContinuousLinearMap.id_apply, id, ContinuousLinearMap.zero_apply] at h3
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  change _ = (0 : ℝ) at h3
  rw [← mul_right_inj' hq.ne']
  field_simp
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m ≤ 1, ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (x : V n) (hx : x ∈ energySurface H) :
    Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 1) ∧
    Tendsto (fun p : ℕ × V n => fderiv ℝ (scaleToS (Hs p.1)) p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (-(fderiv ℝ H x x)⁻¹ • fderiv ℝ H x)) :=
  nbla_main H hH Hs hHs hconv x hx

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Continuity of the radial scale in the level. Let `Hs k → H` in `C^1_loc`, all levels strictly star-shaped, and let `x ∈ S = H⁻¹(1)`.
Then, as `k → ∞` and `y → x` jointly, the radial scale `scaleToS (Hs k) y` tends to `1`, and its derivative at `y` tends to
`-dH(x) / dH(x) x`. -/
theorem tendsto_scaleToS_of_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m ≤ 1, ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (x : V n) (hx : x ∈ energySurface H) :
    Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 1) ∧
    Tendsto (fun p : ℕ × V n => fderiv ℝ (scaleToS (Hs p.1)) p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (-(fderiv ℝ H x x)⁻¹ • fderiv ℝ H x)) := by
  first
  | exact _root_.solution H hH Hs hHs hconv x hx
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
