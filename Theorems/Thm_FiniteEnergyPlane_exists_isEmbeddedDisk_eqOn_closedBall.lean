import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection

section




namespace FiniteEnergyPlane

section TNBD

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal Real ENNReal

private theorem tnb_ne_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) :
    x ≠ 0 := by
  rintro rfl
  have := hH.2.2 _ hx
  rw [map_zero] at this
  exact lt_irrefl _ this

private theorem tnb_proj_self (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) :
    proj H x = x := by
  simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos

/-- The radial projection has derivative the identity on `T_x S`. -/
private theorem tnb_proj_fderiv (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1)
    {v : V 1} (hv : fderiv ℝ H x v = 0) : fderiv ℝ (proj H) x v = v := by
  have hne := tnb_ne_zero H hH hx
  have hself := tnb_proj_self H hH hx
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) x :=
    ((contDiffAt_aCoord_proj H hH x hne).2.differentiableAt (by simp)).hasFDerivAt
  have hp' : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) (proj H x) := by rw [hself]; exact hp
  have hH' : HasFDerivAt H (fderiv ℝ H x) (proj H x) := by
    rw [hself]; exact (hH.1.differentiable (by simp) x).hasFDerivAt
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hne
  have h1 : (fderiv ℝ (proj H) x).comp (fderiv ℝ (proj H) x) = fderiv ℝ (proj H) x := by
    refine HasFDerivAt.unique ((hp'.comp x hp).congr_of_eventuallyEq ?_) hp
    filter_upwards [hnear] with y hy
    exact (tnb_proj_self H hH (proj_mem_energySurface H hH y hy)).symm
  have h2 : (fderiv ℝ H x).comp (fderiv ℝ (proj H) x) = 0 := by
    refine HasFDerivAt.unique ((hH'.comp x hp).congr_of_eventuallyEq
      (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
    filter_upwards [hnear] with y hy
    exact (proj_mem_energySurface H hH y hy).symm
  have h3 : fderiv ℝ (proj H) x (fderiv ℝ (proj H) x v - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun L => L v) h1
  obtain ⟨c, hc⟩ := (fderiv_proj_eq_zero_iff H hH x hne _).1 h3
  have h4 : fderiv ℝ H x (fderiv ℝ (proj H) x v - v) = 0 := by
    rw [map_sub, hv, sub_zero]
    exact congrArg (fun L => L v) h2
  rw [hc, map_smul, smul_eq_mul] at h4
  have h5 : c = 0 := (mul_eq_zero.1 h4).resolve_right (hH.2.2 x hx).ne'
  rw [h5, zero_smul] at hc
  exact sub_eq_zero.1 hc

/-- A disk thickened in the direction `N`, inside `S`. -/
private noncomputable def tnbT (H : V 1 → ℝ) (e N : ℂ → V 1) (p : ℂ × ℝ) : V 1 :=
  proj H (e p.1 + p.2 • N p.1)

section
variable (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e N : ℂ → V 1) (ρ : ℝ)
  (he : IsEmbeddedDisk H e ρ) (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
  (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
include hH he hN

private theorem tnbT_zero {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : tnbT H e N (ζ, 0) = e ζ := by
  simp only [tnbT, zero_smul, add_zero]
  exact tnb_proj_self H hH (he.2.2.1 hζ)

private theorem tnbT_nice {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
    ∀ᶠ p in 𝓝 ((ζ, 0) : ℂ × ℝ), ContDiffAt ℝ ∞ (tnbT H e N) p ∧ H (tnbT H e N p) = 1 := by
  have hin : ∀ p : ℂ × ℝ, p.1 ∈ ball (0 : ℂ) ρ →
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => e p.1 + p.2 • N p.1) p := fun p hp =>
    (he.1.contDiffAt.comp p contDiffAt_fst).add
      (contDiffAt_snd.smul ((hN p.1 hp).comp p contDiffAt_fst))
  have h1 : ∀ᶠ p in 𝓝 ((ζ, 0) : ℂ × ℝ), p.1 ∈ ball (0 : ℂ) ρ :=
    continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds hζ)
  have h2 : ∀ᶠ p in 𝓝 ((ζ, 0) : ℂ × ℝ), e p.1 + p.2 • N p.1 ≠ 0 :=
    (hin (ζ, 0) hζ).continuousAt.eventually_ne (by
      simpa using tnb_ne_zero H hH (he.2.2.1 hζ))
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨(contDiffAt_aCoord_proj H hH _ hp2).2.comp p (hin p hp1),
    proj_mem_energySurface H hH _ hp2⟩

include hNT in
private theorem tnbT_fderiv {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) (v : ℂ) (s : ℝ) :
    fderiv ℝ (tnbT H e N) (ζ, 0) (v, s) = fderiv ℝ e ζ v + s • N ζ := by
  have hx : H (e ζ) = 1 := he.2.2.1 hζ
  have hed : HasFDerivAt e (fderiv ℝ e ζ) ζ := (he.1.differentiable (by simp) ζ).hasFDerivAt
  have hNd : HasFDerivAt N (fderiv ℝ N ζ) ζ := ((hN ζ hζ).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (Prod.fst : ℂ × ℝ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) (ζ, 0) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℂ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) (ζ, 0) :=
    hasFDerivAt_snd
  have h1 := (hed.comp (ζ, (0 : ℝ)) hf).add (hs.smul (hNd.comp (ζ, (0 : ℝ)) hf))
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) (e ζ))
      ((fun p : ℂ × ℝ => e p.1 + p.2 • N p.1) (ζ, 0)) := by
    simp only [zero_smul, add_zero]
    exact ((contDiffAt_aCoord_proj H hH _ (tnb_ne_zero H hH hx)).2.differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (tnbT H e N) _ (ζ, (0 : ℝ)) := hp.comp (ζ, (0 : ℝ)) h1
  rw [h2.fderiv]
  have hT : fderiv ℝ H (e ζ) (fderiv ℝ e ζ v) = 0 := by
    have hHd : HasFDerivAt H (fderiv ℝ H (e ζ)) (e ζ) := (hH.1.differentiable (by simp) _).hasFDerivAt
    have h3 : (fderiv ℝ H (e ζ)).comp (fderiv ℝ e ζ) = 0 := by
      refine HasFDerivAt.unique ((hHd.comp ζ hed).congr_of_eventuallyEq
        (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
      exact (he.2.2.1 hw).symm
    exact congrArg (fun L => L v) h3
  have h4 := tnb_proj_fderiv H hH hx (v := fderiv ℝ e ζ v + s • N ζ)
    (by rw [map_add, map_smul, hT, hNT ζ hζ]; simp)
  simpa using h4

end

private theorem tnb_injOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f f' x) (hi : Function.Injective f') :
    ∃ δ > 0, Set.InjOn f (Metric.ball x δ) := by
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith (𝕜 := ℝ) (f' : E →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.mpr hi)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlow : ∀ v : E, ‖v‖ ≤ K * ‖f' v‖ := by
    intro v
    have := hanti.le_mul_dist v 0
    simpa [dist_zero_right] using this
  have hc : (0 : ℝ) < 1 / (2 * K) := by positivity
  have hev := (hasStrictFDerivAt_iff_isLittleO.mp hf).def hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  have hmem : ((a, b) : E × E) ∈ Metric.ball ((x, x) : E × E) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)
  have h1 := hball _ hmem
  simp only [hab, sub_self, zero_sub, norm_neg] at h1
  have h2 := hlow (a - b)
  have h3 : K * ‖f' (a - b)‖ ≤ K * (1 / (2 * K) * ‖a - b‖) :=
    mul_le_mul_of_nonneg_left h1 hK'.le
  have h4 : K * (1 / (2 * K) * ‖a - b‖) = ‖a - b‖ / 2 := by
    field_simp
  have h5 : ‖a - b‖ ≤ 0 := by
    have := norm_nonneg (a - b)
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h5)

private theorem tnb_inj_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ u ∈ 𝓝 x, InjOn f u := by
  obtain ⟨δ, hδ, h⟩ := tnb_injOn_ball hf hinj
  exact ⟨_, ball_mem_nhds x hδ, h⟩

/-- The collar of small area. -/
private theorem tnb_collar_volume {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    volume (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - ε)) ≤ ENNReal.ofReal (2 * π * ε) := by
  rw [measure_diff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Complex.volume_ball, Complex.volume_ball]
  have h1 : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]; rfl
  rw [h1, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos (mul_pos hε hε)]

end TNBD

section TNBE1

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4 Plane hamiltonianVectorField)

/-- A disk in `S` that is embedded on the closed unit disk extends slightly beyond it inside `S`. -/
private theorem tnb_extend (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (f : ℂ → V 1)
    (hf : ContDiff ℝ ∞ f) (hS : Set.MapsTo f (closedBall 0 1) (energySurface H))
    (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsEmbeddedDisk H e ρ ∧ Set.EqOn e f (closedBall 0 1) := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0 := by
    intro z hz h
    have h1 : H (f z) = 1 := hS hz
    have := hH.2.2 _ h1
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  let g : ℂ → V 1 := fun z => proj H (f z)
  have hgd : ∀ z, f z ≠ 0 → ContDiffAt ℝ ∞ g z := fun z hz =>
    (contDiffAt_aCoord_proj H hH (f z) hz).2.comp z hf.contDiffAt
  have hgf : Set.EqOn g f (closedBall 0 1) := fun z hz => by
    simpa using proj_smul_eq_of_mem_energySurface H hH (f z) (hS hz) 1 one_pos
  have hgi : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ g z) := by
    intro z hz
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
      uniqueDiffOn_convex (convex_closedBall _ _)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ z hz
    have h1 := ((hgd z (hne z hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : ℂ) 1)
    have h2 := (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : ℂ) 1)
    rw [hu.eq h1 (h2.congr hgf (hgf hz))]
    exact himm z hz
  obtain ⟨t, ht, htinj⟩ := Set.InjOn.exists_mem_nhdsSet (f := g) (s := closedBall (0 : ℂ) 1)
    (hinj.congr hgf.symm) (isCompact_closedBall _ _)
    (fun z hz => (hgd z (hne z hz)).continuousAt)
    (fun z hz => by
      obtain ⟨δ, hδ, h⟩ := tnb_injOn_ball
        ((hgd z (hne z hz)).hasStrictFDerivAt (by simp)) (hgi z hz)
      exact ⟨_, ball_mem_nhds z hδ, h⟩)
  have ht2 : {z | f z ≠ 0} ∈ 𝓝ˢ (closedBall (0 : ℂ) 1) :=
    mem_nhdsSet_iff_forall.2 fun z hz => hf.continuous.continuousAt.eventually_ne (hne z hz)
  have ht3 : {z | Function.Injective (fderiv ℝ g z)} ∈ 𝓝ˢ (closedBall (0 : ℂ) 1) := by
    refine mem_nhdsSet_iff_forall.2 fun z hz => ?_
    have hc : ContinuousAt (fderiv ℝ g) z :=
      ((hgd z (hne z hz)).fderiv_right (m := 0) (by simp)).continuousAt
    exact hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds (hgi z hz))
  obtain ⟨U, hUo, hU, hUt⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (inter_mem ht ht2) ht3)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hUo hU
  have hb : ∀ z : ℂ, ‖z‖ < 1 + δ → z ∈ t ∧ f z ≠ 0 ∧ Function.Injective (fderiv ℝ g z) := by
    intro z hz
    have : z ∈ thickening δ (closedBall (0 : ℂ) 1) := by
      rw [thickening_closedBall hδ zero_le_one]; simpa [add_comm] using hz
    have := hUt (hδU this)
    exact ⟨this.1.1, this.1.2, this.2⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 3, 1 + δ / 2, by positivity, by linarith⟩
  let e : ℂ → V 1 := fun z => χ z • g z
  have heq : ∀ z ∈ closedBall (0 : ℂ) (1 + δ / 3), e z = g z := fun z hz => by
    simp only [e]; rw [χ.one_of_mem_closedBall hz, one_smul]
  have hev : ∀ z ∈ ball (0 : ℂ) (1 + δ / 3), e =ᶠ[𝓝 z] g := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using heq w (ball_subset_closedBall hw)
  refine ⟨e, 1 + δ / 3, ⟨?_, by linarith, ?_, ?_, ?_⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 1 + δ
    · exact χ.contDiff.contDiffAt.smul (hgd z (hb z hz).2.1)
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        simp only [mem_closedBall, dist_zero_right, not_le]
        change 1 + δ / 2 < ‖z‖
        linarith [not_lt.1 hz]
      have h0 : e =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
        simp only [e]; rw [hw]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro z hz
    rw [heq z (ball_subset_closedBall hz)]
    have hz' : ‖z‖ < 1 + δ := by have := mem_ball_zero_iff.1 hz; linarith
    exact proj_mem_energySurface H hH _ (hb z hz').2.1
  · intro z hz w hw hzw
    rw [heq z (ball_subset_closedBall hz), heq w (ball_subset_closedBall hw)] at hzw
    have hz' : ‖z‖ < 1 + δ := by have := mem_ball_zero_iff.1 hz; linarith
    have hw' : ‖w‖ < 1 + δ := by have := mem_ball_zero_iff.1 hw; linarith
    exact htinj (hb z hz').1 (hb w hw').1 hzw
  · intro z hz
    rw [(hev z hz).fderiv_eq]
    have hz' : ‖z‖ < 1 + δ := by have := mem_ball_zero_iff.1 hz; linarith
    exact (hb z hz').2.2
  · intro z hz
    rw [heq z (closedBall_subset_closedBall (by linarith) hz), hgf hz]


end TNBE1

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (f : ℂ → V 1) (hf : ContDiff ℝ ∞ f) (hS : Set.MapsTo f (closedBall 0 1) (energySurface H))
    (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsEmbeddedDisk H e ρ ∧ Set.EqOn e f (closedBall 0 1) :=
  tnb_extend H hH f hf hS hinj himm

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A smooth map that embeds the closed unit disk into `S` agrees there with a smooth map that embeds a
slightly larger open disk into `S`. -/
theorem exists_isEmbeddedDisk_eqOn_closedBall (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (f : ℂ → V 1) (hf : ContDiff ℝ ∞ f) (hS : Set.MapsTo f (closedBall 0 1) (energySurface H))
    (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsEmbeddedDisk H e ρ ∧ Set.EqOn e f (closedBall 0 1) := by
  first
  | exact _root_.solution H hH f hf hS hinj himm
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
