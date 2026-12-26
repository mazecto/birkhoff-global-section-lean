import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff

section




namespace FiniteEnergyPlane

section TNBB

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4)

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  let p : Fin (2 * (1 + 1)) → (V 1 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p 0).smulRight (p 1) - (p 1).smulRight (p 0) + (p 2).smulRight (p 3) - (p 3).smulRight (p 2)

private theorem tnb_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem tnbW_apply (u v : V 1) : tnbW u v = omega0 u v := by
  rw [tnb_omega]; simp [tnbW]

private theorem tnbW_anti (u v : V 1) : tnbW u v = -tnbW v u := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; ring

private theorem tnb_clm_apply (L : V 1 →L[ℝ] ℝ) (v : V 1) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V 1) = v k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

/-- `ω₀(X_H, v) = -dH(v)`. -/
private theorem tnbW_ham (H : V 1 → ℝ) (y v : V 1) : tnbW (hamVF H y) v = -fderiv ℝ H y v := by
  rw [tnbW_apply, tnb_omega, tnb_clm_apply]
  change _ = -∑ k : Fin 4, (v : Fin 4 → ℝ) k * fderiv ℝ H y (Pi.single k 1)
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  ring

private theorem tnb_ham_smooth (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamVF H) := by
  have h : ∀ k : Fin (2 * (1 + 1)), ContDiff ℝ ∞ fun x => fderiv ℝ H x (Pi.single k 1) := fun k =>
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine contDiff_pi.2 fun k => ?_
  unfold hamVF j0 grad
  split_ifs
  · exact (h _).neg
  · exact h _


end TNBB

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

section TNBE2

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- A function that vanishes on `{0} × ℝ` with negative normal derivative. -/
private theorem tnb_density (d : ℝ × ℝ → ℝ) (q₀ : ℝ) (hq₀ : 0 < q₀)
    (hd : ∀ x : ℝ × ℝ, |x.1| < q₀ → ContDiffAt ℝ 1 d x) (hper : ∀ q s, d (q, s + 1) = d (q, s))
    (h0 : ∀ s, d (0, s) = 0) (hneg : ∀ s, fderiv ℝ d (0, s) (1, 0) < 0) :
    ∃ δ > 0, δ ≤ q₀ ∧ ∀ q, 0 < q → q < δ → ∀ s, d (q, s) < 0 := by
  have hK : IsCompact ((fun s : ℝ => ((0, s) : ℝ × ℝ)) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨W, hWo, hKW, hWU⟩ := mem_nhdsSet_iff_exists.1 (mem_nhdsSet_iff_forall.2
    (show ∀ x ∈ (fun s : ℝ => ((0, s) : ℝ × ℝ)) '' Icc 0 1,
        {x : ℝ × ℝ | |x.1| < q₀ ∧ fderiv ℝ d x (1, 0) < 0} ∈ 𝓝 x by
      rintro _ ⟨s, -, rfl⟩
      have h1 : ContinuousAt (fun x : ℝ × ℝ => fderiv ℝ d x (1, 0)) (0, s) :=
        (((hd (0, s) (by simpa using hq₀)).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
          continuousAt_const
      have h2 : ContinuousAt (fun x : ℝ × ℝ => |x.1|) (0, s) := by fun_prop
      exact (h2.eventually (gt_mem_nhds (by simpa using hq₀))).and
        (h1.eventually (gt_mem_nhds (hneg s)))))
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hWo hKW
  refine ⟨min δ q₀, lt_min hδ hq₀, min_le_right _ _, fun q hq hqδ s => ?_⟩
  obtain ⟨s', hs', hse⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => d (q, s)) (c := 1)
    (fun s => hper q s) one_pos s
  have hse' : d (q, s) = d (q, s') := hse
  rw [hse', ← h0 s']
  have hin : ∀ r, 0 ≤ r → r ≤ q → |r| < q₀ ∧ fderiv ℝ d (r, s') (1, 0) < 0 := by
    intro r hr hrq
    have hm : ((r, s') : ℝ × ℝ) ∈ thickening δ ((fun s : ℝ => ((0, s) : ℝ × ℝ)) '' Icc 0 1) := ?_
    · exact hWU (h hm)
    rw [mem_thickening_iff]
    refine ⟨(0, s'), ⟨s', Ico_subset_Icc_self hs', rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hr]
    exact max_lt (hrq.trans_lt (hqδ.trans_le (min_le_left _ _))) hδ
  have hder : ∀ r, 0 ≤ r → r ≤ q → HasDerivAt (fun r => d (r, s')) (fderiv ℝ d (r, s') (1, 0)) r := by
    intro r hr hrq
    exact ((hd (r, s') (hin r hr hrq).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r s'))
  have := strictAntiOn_of_deriv_neg (convex_Icc 0 q)
    (fun r hr => (hder r hr.1 hr.2).continuousAt.continuousWithinAt) (fun r hr => by
      rw [interior_Icc] at hr
      rw [(hder r hr.1.le hr.2.le).deriv]; exact (hin r hr.1.le hr.2.le).2)
  exact this ⟨le_rfl, hq.le⟩ ⟨hq.le, le_rfl⟩ hq

/-- The twisted disk in polar coordinates `(q, s)`, `z = (1 - q) c(s)`. -/
private noncomputable def tnbF (H : V 1 → ℝ) (e N : ℂ → V 1) (c : ℝ → ℂ) (ϑ : ℝ → ℝ) (x : ℝ × ℝ) : V 1 :=
  tnbT H e N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2, x.1 * Real.sin (ϑ x.2))

private theorem tnbe_density (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e N : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0) (q₀ : ℝ) (hq₀ : 0 < q₀)
    (hreg : ∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
      ContDiffAt ℝ ∞ (tnbT H e N) p ∧ H (tnbT H e N p) = 1)
    (c : ℝ → ℂ) (hcC : ContDiff ℝ ∞ c) (hc1 : ∀ s, ‖c s‖ = 1) (hcp : ∀ s, c (s + 1) = c s)
    (ϑ : ℝ → ℝ) (hϑC : ContDiff ℝ ∞ ϑ) (hϑp : ∀ s, ϑ (s + 1) = ϑ s) (T : ℝ)
    (hy : ∀ s, HasDerivAt (fun s => e (c s)) (T • hamVF H (e (c s))) s)
    (W : ℝ → V 1) (hW : ∀ s, W s =
      Real.cos (ϑ s) • (-fderiv ℝ e (c s) (c s)) + Real.sin (ϑ s) • N (c s))
    (hneg : ∀ s, tnbW (W s) (deriv W s - T • fderiv ℝ (hamVF H) (e (c s)) (W s)) < 0) :
    ∃ δ > 0, δ ≤ q₀ ∧ ∀ q, 0 < q → q < δ → ∀ s,
      DifferentiableAt ℝ (tnbF H e N c ϑ) (q, s) ∧
      tnbW (fderiv ℝ (tnbF H e N c ϑ) (q, s) (1, 0)) (fderiv ℝ (tnbF H e N c ϑ) (q, s) (0, 1)) < 0 := by
  set F := tnbF H e N c ϑ with hFdef
  let g : ℝ × ℝ → ℂ × ℝ := fun x =>
    ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2, x.1 * Real.sin (ϑ x.2))
  have hg : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ϑ x.2 := hϑC.comp contDiff_snd
    exact ((contDiff_const.sub (contDiff_fst.mul (Real.contDiff_cos.comp h1))).smul
      (hcC.comp contDiff_snd)).prodMk (contDiff_fst.mul (Real.contDiff_sin.comp h1))
  have hF : ∀ x : ℝ × ℝ, |x.1| ≤ q₀ → ContDiffAt ℝ ∞ F x ∧ H (F x) = 1 := by
    intro x hx
    have h1 : ‖g x - (c x.2, 0)‖ ≤ q₀ := by
      have e1 : g x - (c x.2, 0) = (-(x.1 * Real.cos (ϑ x.2)) • c x.2, x.1 * Real.sin (ϑ x.2)) := by
        refine Prod.ext ?_ ?_
        · simp only [g, Prod.fst_sub, sub_smul, one_smul, neg_smul]; ring
        · simp [g]
      rw [e1, Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [norm_smul, hc1, mul_one, norm_neg, Real.norm_eq_abs, abs_mul]
        have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ϑ x.2)) (abs_nonneg x.1)
        linarith
      · simp only [Real.norm_eq_abs, abs_mul]
        have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ϑ x.2)) (abs_nonneg x.1)
        linarith
    obtain ⟨h2, h3⟩ := hreg _ (hc1 x.2) _ h1
    exact ⟨h2.comp x hg.contDiffAt, h3⟩
  have hF0 : ∀ s, F (0, s) = e (c s) := by
    intro s
    have := tnbT_zero H hH e N ρ he hN (ζ := c s) (by simpa [hc1] using he.2.1)
    simp only [hFdef, tnbF, zero_mul, sub_zero, one_smul]
    exact this
  have hz : ∀ s : ℝ, |((0, s) : ℝ × ℝ).1| ≤ q₀ := fun s => by simpa using hq₀.le
  have hFd : ∀ x : ℝ × ℝ, |x.1| ≤ q₀ → HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF x hx).1.differentiableAt (by simp)).hasFDerivAt
  have hs2 : ∀ q s : ℝ, HasDerivAt (fun t : ℝ => ((q, t) : ℝ × ℝ)) (0, 1) s := fun q s =>
    (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
  have hs1 : ∀ q s : ℝ, HasDerivAt (fun t : ℝ => ((t, s) : ℝ × ℝ)) (1, 0) q := fun q s =>
    (hasDerivAt_id q).prodMk (hasDerivAt_const q s)
  have hFs0 : ∀ s, fderiv ℝ F (0, s) (0, 1) = T • hamVF H (e (c s)) := by
    intro s
    have h1 := (hFd (0, s) (hz s)).comp_hasDerivAt s (hs2 0 s)
    have h2 : (F ∘ fun t : ℝ => ((0, t) : ℝ × ℝ)) = fun s => e (c s) := funext hF0
    rw [h2] at h1
    exact h1.unique (hy s)
  have hFq0 : ∀ s, fderiv ℝ F (0, s) (1, 0) = W s := by
    intro s
    have hcb : c s ∈ ball (0 : ℂ) ρ := by simpa [hc1] using he.2.1
    have h1 : HasDerivAt (fun q : ℝ => g (q, s))
        (-(Real.cos (ϑ s)) • c s, Real.sin (ϑ s)) 0 := by
      have a1 : HasDerivAt (fun q : ℝ => 1 - q * Real.cos (ϑ s)) (-(Real.cos (ϑ s))) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos (ϑ s))).const_sub 1
      have a2 : HasDerivAt (fun q : ℝ => q * Real.sin (ϑ s)) (Real.sin (ϑ s)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.sin (ϑ s))
      exact (a1.smul_const (c s)).prodMk a2
    have hG : HasFDerivAt (tnbT H e N) (fderiv ℝ (tnbT H e N) (c s, 0)) (g (0, s)) := by
      have e1 : g (0, s) = (c s, 0) := by simp [g]
      rw [e1]
      exact ((tnbT_nice H hH e N ρ he hN hcb).self_of_nhds.1.differentiableAt
        (by simp)).hasFDerivAt
    have h2 := hG.comp_hasDerivAt (0 : ℝ) h1
    have h3 := (hFd (0, s) (hz s)).comp_hasDerivAt (0 : ℝ) (hs1 0 s)
    rw [h3.unique h2, tnbT_fderiv H hH e N ρ he hN hNT hcb, hW, map_smul]
    simp
  have hnb : ∀ x : ℝ × ℝ, |x.1| < q₀ → ∀ᶠ y in 𝓝 x, |y.1| ≤ q₀ := by
    intro x hx
    have h2 : ContinuousAt (fun x : ℝ × ℝ => |x.1|) x := by fun_prop
    filter_upwards [h2.eventually (gt_mem_nhds hx)] with y hy using hy.le
  have hFtan : ∀ x : ℝ × ℝ, |x.1| < q₀ → ∀ v, fderiv ℝ H (F x) (fderiv ℝ F x v) = 0 := by
    intro x hx v
    have h3 : (fderiv ℝ H (F x)).comp (fderiv ℝ F x) = 0 := by
      refine HasFDerivAt.unique (((hH.1.differentiable (by simp) (F x)).hasFDerivAt.comp x
        (hFd x hx.le)).congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
      filter_upwards [hnb x hx] with y hy using (hF y hy).2.symm
    exact congrArg (fun L => L v) h3
  let Z : ℝ × ℝ → V 1 := fun x => fderiv ℝ F x (0, 1) - T • hamVF H (F x)
  let d : ℝ × ℝ → ℝ := fun x => tnbW (fderiv ℝ F x (1, 0)) (Z x)
  have hXs := tnb_ham_smooth H hH.1
  have hDF : ∀ x : ℝ × ℝ, |x.1| ≤ q₀ → ContDiffAt ℝ ∞ (fderiv ℝ F) x := fun x hx =>
    (hF x hx).1.fderiv_right (by simp)
  have hZC : ∀ x : ℝ × ℝ, |x.1| ≤ q₀ → ContDiffAt ℝ ∞ Z x := fun x hx =>
    ((hDF x hx).clm_apply contDiffAt_const).sub
      ((hXs.contDiffAt.comp x (hF x hx).1).const_smul T)
  have hdC : ∀ x : ℝ × ℝ, |x.1| ≤ q₀ → ContDiffAt ℝ ∞ d x := fun x hx =>
    (tnbW.contDiff.contDiffAt.comp x ((hDF x hx).clm_apply contDiffAt_const)).clm_apply (hZC x hx)
  have hZ0 : ∀ s, Z (0, s) = 0 := fun s => by simp only [Z]; rw [hFs0, hF0, sub_self]
  have hFper : ∀ x : ℝ × ℝ, F (x + (0, 1)) = F x := by
    intro x; simp only [hFdef, tnbF, Prod.fst_add, Prod.snd_add, add_zero, hcp, hϑp]
  have hDper : ∀ x : ℝ × ℝ, fderiv ℝ F (x + (0, 1)) = fderiv ℝ F x := by
    intro x
    rw [← fderiv_comp_add_right]
    congr 1; exact funext hFper
  obtain ⟨δ, hδ, hδq, h⟩ := tnb_density d q₀ hq₀
    (fun x hx => (hdC x hx.le).of_le (by exact_mod_cast le_top))
    (fun q s => by
      have e1 : ((q, s + 1) : ℝ × ℝ) = (q, s) + (0, 1) := by simp
      simp only [d, Z]; rw [e1, hDper, hFper])
    (fun s => by simp only [d]; rw [hZ0, map_zero])
    (fun s => by
      have hA : HasFDerivAt (fun x => fderiv ℝ F x (1, 0)) _ (0, s) :=
        (((hDF _ (hz s)).differentiableAt (by simp)).hasFDerivAt).clm_apply
          (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (0, s))
      have hZd := ((hZC _ (hz s)).differentiableAt (by simp)).hasFDerivAt
      have h1 := (tnbW.hasFDerivAt.comp (0, s) hA).clm_apply hZd
      have h1' : HasFDerivAt d _ (0, s) := h1
      have h2 : fderiv ℝ d (0, s) (1, 0) = tnbW (W s) (fderiv ℝ Z (0, s) (1, 0)) := by
        rw [h1'.fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, Function.comp, hZ0, map_zero, add_zero, hFq0]
      have hZ1 : fderiv ℝ Z (0, s) (1, 0) =
          fderiv ℝ (fderiv ℝ F) (0, s) (1, 0) (0, 1) -
            T • fderiv ℝ (hamVF H) (e (c s)) (W s) := by
        have a1 := (((hDF _ (hz s)).differentiableAt (by simp)).hasFDerivAt).clm_apply
          (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (0, s))
        have a2 := (((hXs.differentiable (by simp) (F (0, s))).hasFDerivAt).comp (0, s)
          (hFd (0, s) (hz s))).const_smul T
        have a3 : HasFDerivAt Z _ (0, s) := a1.sub a2
        rw [a3.fderiv, ← hFq0 s, ← hF0 s]
        simp
      have hWd : deriv W s = fderiv ℝ (fderiv ℝ F) (0, s) (1, 0) (0, 1) := by
        have b1 := ((hDF _ (hz s)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          (hs2 0 s)
        have b2 := b1.clm_apply (hasDerivAt_const s ((1, 0) : ℝ × ℝ))
        have b3 : (fun t : ℝ => (fderiv ℝ F ∘ fun t : ℝ => ((0, t) : ℝ × ℝ)) t (1, 0)) = W :=
          funext hFq0
        rw [b3] at b2
        rw [b2.deriv, map_zero, add_zero]
        exact ((hF _ (hz s)).1.isSymmSndFDerivAt (by
          simp only [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq (0, 1) (1, 0)
      rw [h2, hZ1, ← hWd]
      exact hneg s)
  refine ⟨δ, hδ, hδq, fun q hq hqδ s => ?_⟩
  have hq1 : |((q, s) : ℝ × ℝ).1| < q₀ := by
    simp only [abs_of_pos hq]; linarith
  refine ⟨(hF _ hq1.le).1.differentiableAt (by simp), ?_⟩
  have h1 := h q hq hqδ s
  simp only [d, Z] at h1
  rw [map_sub, map_smul, tnbW_anti _ (hamVF H _), tnbW_ham, hFtan _ hq1] at h1
  simpa using h1


end TNBE2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e N : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0) (q₀ : ℝ) (hq₀ : 0 < q₀)
    (hreg : ∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => proj H (e p.1 + p.2 • N p.1)) p ∧
        H (proj H (e p.1 + p.2 • N p.1)) = 1)
    (c : ℝ → ℂ) (hcC : ContDiff ℝ ∞ c) (hc1 : ∀ s, ‖c s‖ = 1) (hcp : ∀ s, c (s + 1) = c s)
    (ϑ : ℝ → ℝ) (hϑC : ContDiff ℝ ∞ ϑ) (hϑp : ∀ s, ϑ (s + 1) = ϑ s) (T : ℝ)
    (hy : ∀ s, HasDerivAt (fun s => e (c s)) (T • hamVF H (e (c s))) s)
    (W : ℝ → V 1) (hW : ∀ s, W s =
      Real.cos (ϑ s) • (-fderiv ℝ e (c s) (c s)) + Real.sin (ϑ s) • N (c s))
    (hneg : ∀ s, omega0 (W s) (deriv W s - T • fderiv ℝ (hamVF H) (e (c s)) (W s)) < 0) :
    ∃ δ > 0, δ ≤ q₀ ∧ ∀ q, 0 < q → q < δ → ∀ s,
      DifferentiableAt ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) ∧
      omega0 (fderiv ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) (1, 0))
        (fderiv ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) (0, 1)) < 0 :=
  by simp only [← tnbW_apply] at hneg ⊢; exact tnbe_density H hH e N ρ he hN hNT q₀ hq₀ hreg c hcC hc1 hcp ϑ hϑC hϑp T hy W hW hneg

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- If the first-order direction `W` of the surface `F(q, s)` along the orbit `y = e ∘ c` satisfies
`ω₀(W, W' - T DX_H W) < 0`, then `ω₀(∂_q F, ∂_s F) < 0` for small `q > 0`, uniformly in `s`. -/
theorem exists_omega0_polar_neg_of_boundary (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e N : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0) (q₀ : ℝ) (hq₀ : 0 < q₀)
    (hreg : ∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => proj H (e p.1 + p.2 • N p.1)) p ∧
        H (proj H (e p.1 + p.2 • N p.1)) = 1)
    (c : ℝ → ℂ) (hcC : ContDiff ℝ ∞ c) (hc1 : ∀ s, ‖c s‖ = 1) (hcp : ∀ s, c (s + 1) = c s)
    (ϑ : ℝ → ℝ) (hϑC : ContDiff ℝ ∞ ϑ) (hϑp : ∀ s, ϑ (s + 1) = ϑ s) (T : ℝ)
    (hy : ∀ s, HasDerivAt (fun s => e (c s)) (T • hamVF H (e (c s))) s)
    (W : ℝ → V 1) (hW : ∀ s, W s =
      Real.cos (ϑ s) • (-fderiv ℝ e (c s) (c s)) + Real.sin (ϑ s) • N (c s))
    (hneg : ∀ s, omega0 (W s) (deriv W s - T • fderiv ℝ (hamVF H) (e (c s)) (W s)) < 0) :
    ∃ δ > 0, δ ≤ q₀ ∧ ∀ q, 0 < q → q < δ → ∀ s,
      DifferentiableAt ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) ∧
      omega0 (fderiv ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) (1, 0))
        (fderiv ℝ (fun x : ℝ × ℝ => proj H (e ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2) +
          (x.1 * Real.sin (ϑ x.2)) • N ((1 - x.1 * Real.cos (ϑ x.2)) • c x.2))) (q, s) (0, 1)) < 0 := by
  first
  | exact _root_.solution H hH e N ρ he hN hNT q₀ hq₀ hreg c hcC hc1 hcp ϑ hϑC hϑp T hy W hW hneg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
