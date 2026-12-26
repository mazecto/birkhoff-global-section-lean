import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendsto_scaleToS_of_tendsto
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_of_fderiv_eq_comp
import Theorems.Thm_IteratedFDeriv_tendstoUniformlyOn_fderiv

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

/-- The derivative of `scaleToS`. -/
private theorem l1_fderiv {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n) (hp : y ≠ 0) :
    0 < fderiv ℝ H (scaleToS H y • y) y ∧ fderiv ℝ (scaleToS H) y =
      (-(scaleToS H y) * (fderiv ℝ H (scaleToS H y • y) y)⁻¹) • fderiv ℝ H (scaleToS H y • y) := by
  obtain ⟨h1, h2⟩ := nbla_scale _ hH y hp
  have hd : HasFDerivAt (scaleToS H) (fderiv ℝ (scaleToS H) y) y :=
    ((nbla_smooth _ hH y hp).differentiableAt (by simp)).hasFDerivAt
  set s := scaleToS H y with hs
  have hHd : HasFDerivAt H (fderiv ℝ H (s • y)) (s • y) :=
    (hH.1.differentiable (by simp) _).hasFDerivAt
  have hsm : HasFDerivAt (fun y => scaleToS H y • y) (s • ContinuousLinearMap.id ℝ (V n) +
      (fderiv ℝ (scaleToS H) y).smulRight y) y := hd.smul (hasFDerivAt_id y)
  have hcomp := HasFDerivAt.comp (g := H) (f := fun y => scaleToS H y • y) y hHd hsm
  have hconst : (H ∘ fun y => scaleToS H y • y) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hp] with y hy
    exact (nbla_scale _ hH y hy).2
  have h0 := hcomp.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hconst)
  have hq : 0 < fderiv ℝ H (s • y) y := by
    have h := hH.2.2 _ h2
    rw [map_smul, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left h1).1 h
  refine ⟨hq, ?_⟩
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

private theorem l1_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n) (hy : y ≠ 0) (r : ℝ) (hr : 0 < r) :
    scaleToS H y = scaleToS H (r • y) * r := by
  have h1 := nbla_scale H hH y hy
  have h2 := nbla_scale H hH (r • y) (smul_ne_zero hr.ne' hy)
  refine (hH.2.1 y hy).unique h1 ⟨mul_pos h2.1 hr, ?_⟩
  rw [← smul_smul]; exact h2.2

/-- Local uniform convergence of the scalings. -/
private theorem l1_lim {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (x : V n) (hx : x ≠ 0) :
    Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (scaleToS H x)) := by
  obtain ⟨hr, hr1⟩ := nbla_scale H hH x hx
  set r := scaleToS H x with hrdef
  have h := (tendsto_scaleToS_of_tendsto H hH Hs hHs (fun m _ K hK => hconv K (Set.subset_univ _) hK m) (r • x) hr1).1
  have hm : Tendsto (fun p : ℕ × V n => (p.1, r • p.2)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (r • x)) :=
    tendsto_fst.prodMk (tendsto_snd.const_smul r)
  have h2 := (h.comp hm).mul_const r
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x)).eventually (isOpen_ne.mem_nhds hx)] with p hp
  exact (l1_smul (Hs p.1) (hHs p.1) p.2 hp r hr).symm

private theorem tendstoCInftyLocOn_scaleToS_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => scaleToS (Hs k)) (scaleToS H) {y : V n | y ≠ 0} := by
  have hfd : JHolomorphic.TendstoCInftyLocOn (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) Set.univ :=
    fun K hK hKc m => IteratedFDeriv.tendstoUniformlyOn_fderiv m (hconv K hK hKc (m + 1))
  have hsm : ∀ G : V n → ℝ, IsStrictlyStarShapedLevel G → ContDiff ℝ ∞ (fderiv ℝ G) := fun G hG =>
    hG.1.fderiv_right (by simp)
  have hmul : ContDiff ℝ ∞ (fun q : V n × ℝ => q.2 • q.1) := contDiff_snd.smul contDiff_fst
  have hconst : JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => fun q : V n × ℝ => q.2 • q.1) (fun q => q.2 • q.1)
      Set.univ := fun K _ _ m =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε
  have hℓ := tendstoCInftyLocOn_comp isOpen_univ isOpen_univ (fun _ => fun q : V n × ℝ => q.2 • q.1) (fun q => q.2 • q.1)
    (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) (fun _ => hmul.contDiffOn) hmul.contDiffOn
    (fun k => (hsm _ (hHs k)).contDiffOn) (hsm _ hH).contDiffOn (fun _ _ _ => trivial) (fun _ _ => trivial) hconst hfd
  have hev : Continuous fun q : V n × ℝ × (V n →L[ℝ] ℝ) => q.2.2 q.1 :=
    (continuous_snd.comp continuous_snd).clm_apply continuous_fst
  have hevs : ContDiff ℝ ∞ fun q : V n × ℝ × (V n →L[ℝ] ℝ) => q.2.2 q.1 :=
    (contDiff_snd.comp contDiff_snd).clm_apply contDiff_fst
  refine JHolomorphic.tendstoCInftyLocOn_of_fderiv_eq_comp (Z := V n →L[ℝ] ℝ) isOpen_ne
    (W := {q | q.2.2 q.1 ≠ 0}) (isOpen_ne_fun hev continuous_const)
    (fun q => (-q.2.1 * (q.2.2 q.1)⁻¹) • q.2.2) ?_ _ _ (fun k => (hsm _ (hHs k)).comp hmul) ((hsm _ hH).comp hmul) hℓ
    (fun k => scaleToS (Hs k)) (scaleToS H) (fun k y hy => (nbla_smooth _ (hHs k) y hy).contDiffWithinAt)
    (fun k y hy => (l1_fderiv _ (hHs k) y hy).1.ne') (fun y hy => (l1_fderiv _ hH y hy).1.ne')
    (fun k y hy => (l1_fderiv _ (hHs k) y hy).2) (fun y hy => l1_lim H hH Hs hHs hconv y hy)
  exact ((contDiff_fst.comp contDiff_snd).neg.contDiffOn.mul (hevs.contDiffOn.inv fun q hq => hq)).smul
    (contDiff_snd.comp contDiff_snd).contDiffOn

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => scaleToS (Hs k)) (scaleToS H) {y : V n | y ≠ 0} :=
  tendstoCInftyLocOn_scaleToS_of_level_tendsto_aux H hH Hs hHs hconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The radial projections of converging star-shaped levels converge (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`,
with strictly star-shaped levels. Then the scaling functions `y ↦ scaleToS (Hs k) y`, i.e. the `r > 0` with `Hs k (r • y) = 1`,
converge to `scaleToS H` in `C^∞_loc(V n \ {0})`. -/
theorem tendstoCInftyLocOn_scaleToS_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => scaleToS (Hs k)) (scaleToS H) {y : V n | y ≠ 0} := by
  first
  | exact _root_.solution H hH Hs hHs hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
