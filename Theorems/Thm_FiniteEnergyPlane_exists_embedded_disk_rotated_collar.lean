import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_eqOn_closedBall
import Theorems.Thm_FiniteEnergyPlane_exists_collar_twist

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

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl


end TNBB

section TNBC

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- The direction `z / ‖z‖`. -/
private noncomputable def tnbU (z : ℂ) : ℂ := ‖z‖⁻¹ • z

private theorem tnbU_norm {z : ℂ} (h : z ≠ 0) : ‖tnbU z‖ = 1 := by
  rw [tnbU, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

private theorem tnbU_smul (z : ℂ) : ‖z‖ • tnbU z = z := by
  by_cases h : z = 0
  · simp [h]
  · rw [tnbU, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]


end TNBC

section TNBC2

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- The twist maps of a collar of the unit circle. -/
private theorem tnbc_main (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 → ∃ κ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧
      (∀ z, Function.Injective (fderiv ℝ κ z)) ∧ (∀ z, ‖z‖ ≤ 1 - ε → κ z = (z, 0)) ∧
      (∀ z, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖κ z - (z, 0)‖ ≤ C * ε ∧ ‖fderiv ℝ κ z‖ ≤ C ∧
        ‖fderiv ℝ κ z (Complex.I * z) - (Complex.I * z, 0)‖ ≤ C * ε) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, |q| ≤ ε / 2 →
        κ ((1 - q) • u) = ((1 - q * Real.cos (Θ u)) • u, q * Real.sin (Θ u)) := by
  exact exists_collar_twist Θ hΘ


end TNBC2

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

section TNBD2

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal Real ENNReal

private theorem tnb_small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * ε < b := by
  have h : Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝 (a * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h
  exact h.eventually (gt_mem_nhds hb)

private theorem tnb_thick {E : Type*} [NormedAddCommGroup E] {K U : Set E} (hK : IsCompact K)
    (hU : ∀ x ∈ K, U ∈ 𝓝 x) : ∃ δ > 0, ∀ x ∈ K, ∀ p, ‖p - x‖ < δ → p ∈ U := by
  obtain ⟨W, hWo, hKW, hWU⟩ := mem_nhdsSet_iff_exists.1 (mem_nhdsSet_iff_forall.2 hU)
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hWo hKW
  refine ⟨δ, hδ, fun x hx p hp => hWU (h ?_)⟩
  rw [mem_thickening_iff]
  exact ⟨x, hx, by rwa [dist_eq_norm]⟩

private theorem tnbd_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e N : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hind : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ (v : ℂ) (s : ℝ),
      fderiv ℝ e ζ v + s • N ζ = 0 → v = 0 ∧ s = 0)
    (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (r₀ : ℝ) (hr₀ : r₀ < 1) (η : ℝ) (hη : 0 < η)
    (harea : diskArea e < ⊤) :
    ∃ (f : ℂ → V 1) (q₀ : ℝ), 0 < q₀ ∧ ContDiff ℝ ∞ f ∧
      MapsTo f (closedBall 0 1) (energySurface H) ∧ InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) ∧
      (∀ z, ‖z‖ ≤ r₀ → f =ᶠ[𝓝 z] e) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f =ᶠ[𝓝 z] e ∨
        0 < liouville (f z) (fderiv ℝ f z (Complex.I * z))) ∧
      EqOn f e (sphere 0 1) ∧ diskArea f < diskArea e + ENNReal.ofReal η ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, 0 ≤ q → q ≤ q₀ → f ((1 - q) • u) =
        tnbT H e N ((1 - q * Real.cos (Θ u)) • u, q * Real.sin (Θ u))) ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
        ContDiffAt ℝ ∞ (tnbT H e N) p ∧ H (tnbT H e N p) = 1) := by
  set G := tnbT H e N with hG
  have hρ : 1 < ρ := he.2.1
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have hsp : ∀ u : ℂ, ‖u‖ = 1 → u ∈ ball (0 : ℂ) ρ := fun u hu => by simpa [hu] using hρ
  have hG0 : ∀ ζ ∈ ball (0 : ℂ) ρ, G (ζ, 0) = e ζ := fun ζ hζ => tnbT_zero H hH e N ρ he hN hζ
  have hGn := fun ζ (hζ : ζ ∈ ball (0 : ℂ) ρ) => tnbT_nice H hH e N ρ he hN hζ
  have hGd := fun ζ (hζ : ζ ∈ ball (0 : ℂ) ρ) => tnbT_fderiv H hH e N ρ he hN hNT hζ
  have hinc : Continuous fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ) := by fun_prop
  -- regularity and boundedness near the disk
  let U₀ : Set (ℂ × ℝ) := {p | ContDiffAt ℝ ∞ G p ∧ H (G p) = 1}
  have hK₀ : IsCompact ((fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ)) '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image hinc
  obtain ⟨W, hWo, hKW, hWU⟩ := mem_nhdsSet_iff_exists.1 (mem_nhdsSet_iff_forall.2
    (show ∀ x ∈ (fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ)) '' closedBall 0 1, U₀ ∈ 𝓝 x by
      rintro _ ⟨ζ, hζ, rfl⟩; exact hGn ζ (hsub hζ)))
  obtain ⟨δ₀, hδ₀, hδW⟩ := hK₀.exists_cthickening_subset_open hWo hKW
  obtain ⟨M, hM⟩ := (hK₀.cthickening (r := δ₀)).exists_bound_of_continuousOn (f := fderiv ℝ G)
    fun p hp => (((hWU (hδW hp)).1.fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  have hth : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ p : ℂ × ℝ, ‖p - (ζ, 0)‖ ≤ δ₀ →
      p ∈ U₀ ∧ ‖fderiv ℝ G p‖ ≤ M := by
    intro ζ hζ p hp
    have : p ∈ cthickening δ₀ ((fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ)) '' closedBall 0 1) :=
      mem_cthickening_of_dist_le p (ζ, 0) δ₀ _ ⟨ζ, hζ, rfl⟩ (by rwa [dist_eq_norm])
    exact ⟨hWU (hδW this), hM p this⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hth 0 (by simp) (0, 0) (by simpa using hδ₀.le)).2
  -- the circle
  let S : Set (ℂ × ℝ) := (fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ)) '' sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).image hinc
  have himm : ∀ ζ ∈ sphere (0 : ℂ) 1, Function.Injective (fderiv ℝ G (ζ, 0)) := by
    intro ζ hζ
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ h
    rw [hGd ζ (hsub (sphere_subset_closedBall hζ))] at h
    obtain ⟨h1, h2⟩ := hind ζ hζ v s h
    rw [h1, h2]; rfl
  have hSn : ∀ x ∈ S, ContDiffAt ℝ ∞ G x := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (hGn ζ (hsub (sphere_subset_closedBall hζ))).self_of_nhds.1
  have hSinj : InjOn G S := by
    rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩ h
    have h1 := hsub (sphere_subset_closedBall hζ)
    have h2 := hsub (sphere_subset_closedBall hζ')
    simp only [hG0 ζ h1, hG0 ζ' h2] at h
    rw [he.2.2.2.1 h1 h2 h]
  obtain ⟨t, ht, htinj⟩ := hSinj.exists_mem_nhdsSet hS (fun x hx => (hSn x hx).continuousAt)
    (by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact tnb_inj_near ((hSn _ ⟨ζ, hζ, rfl⟩).hasStrictFDerivAt (by simp)) (himm ζ hζ))
  obtain ⟨δ₁, hδ₁, h₁⟩ := tnb_thick hS (U := t ∩ {p | Function.Injective (fderiv ℝ G p)})
    (by
      intro x hx
      refine inter_mem (mem_nhdsSet_iff_forall.1 ht x hx) ?_
      have hc : ContinuousAt (fderiv ℝ G) x :=
        ((hSn x hx).fderiv_right (m := 0) (by simp)).continuousAt
      refine hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      obtain ⟨ζ, hζ, rfl⟩ := hx
      exact himm ζ hζ)
  -- the inner part of the disk stays away from the circle
  have hA : IsCompact (e '' closedBall (0 : ℂ) (1 - δ₁ / 2)) :=
    (isCompact_closedBall _ _).image he.1.continuous
  obtain ⟨δ₂, hδ₂, h₂⟩ := tnb_thick hS (U := {p | G p ∉ e '' closedBall (0 : ℂ) (1 - δ₁ / 2)})
    (by
      intro x hx
      refine (hSn x hx).continuousAt.preimage_mem_nhds (hA.isClosed.isOpen_compl.mem_nhds ?_)
      obtain ⟨ζ, hζ, rfl⟩ := hx
      rintro ⟨w, hw, hwe⟩
      have h1 := hsub (sphere_subset_closedBall hζ)
      have hw1 : ‖w‖ ≤ 1 - δ₁ / 2 := by simpa using hw
      have h2 : w ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
      change e w = G (ζ, 0) at hwe
      rw [hG0 ζ h1] at hwe
      have h3 := he.2.2.2.1 h2 h1 hwe
      rw [h3, mem_sphere_zero_iff_norm.1 hζ] at hw1
      linarith)
  -- positivity of the Liouville form
  have hS' : IsCompact ((fun ζ : ℂ => (((ζ, 0) : ℂ × ℝ), ((Complex.I * ζ, 0) : ℂ × ℝ))) ''
      sphere 0 1) := (isCompact_sphere _ _).image (by fun_prop)
  obtain ⟨δ₃, hδ₃, h₃⟩ := tnb_thick hS'
    (U := {x : (ℂ × ℝ) × (ℂ × ℝ) | 0 < liouville (G x.1) (fderiv ℝ G x.1 x.2)})
    (by
      rintro _ ⟨ζ, hζ, rfl⟩
      have h0 := hsub (sphere_subset_closedBall hζ)
      have hc1 : ContinuousAt (fun x : (ℂ × ℝ) × (ℂ × ℝ) => G x.1)
          ((ζ, 0), (Complex.I * ζ, 0)) :=
        ContinuousAt.comp (f := Prod.fst) (g := G) (hSn _ ⟨ζ, hζ, rfl⟩).continuousAt continuousAt_fst
      have hc2 : ContinuousAt (fun x : (ℂ × ℝ) × (ℂ × ℝ) => fderiv ℝ G x.1)
          ((ζ, 0), (Complex.I * ζ, 0)) :=
        ContinuousAt.comp (f := Prod.fst) (g := fderiv ℝ G)
          ((hSn _ ⟨ζ, hζ, rfl⟩).fderiv_right (m := 0) (by simp)).continuousAt continuousAt_fst
      have hc : ContinuousAt (fun x : (ℂ × ℝ) × (ℂ × ℝ) =>
          liouville (G x.1) (fderiv ℝ G x.1 x.2)) ((ζ, 0), (Complex.I * ζ, 0)) := by
        simp only [tnb_liouville]
        exact ((tnbW.continuous.continuousAt.comp hc1).clm_apply
          (hc2.clm_apply continuousAt_snd)).div_const 2
      refine hc.eventually (lt_mem_nhds ?_)
      simp only
      rw [hG0 ζ h0, hGd ζ h0, zero_smul, add_zero]
      exact hpos ζ hζ)
  obtain ⟨C, hC, hκ⟩ := tnbc_main Θ hΘ
  set A := ‖(tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ)‖ * (M * C) ^ 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  -- the choice of `ε`
  obtain ⟨ε, hε, hε1, hεr, hεa, e0, e1, e1', e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 * ε < 1 / 4 ∧
      1 * ε < 1 - r₀ ∧ (A * (2 * π)) * ε < η ∧ (C + 1) * ε < δ₀ ∧ (C + 1) * ε < δ₁ ∧
      1 * ε < δ₁ / 2 ∧ (C + 1) * ε < δ₂ ∧ (C + 1) * ε < δ₃ := by
    have h := (((((((((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (tnb_small 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
      (tnb_small 1 (sub_pos.2 hr₀))).and (tnb_small (A * (2 * π)) hη)).and
      (tnb_small (C + 1) hδ₀)).and (tnb_small (C + 1) hδ₁)).and
      (tnb_small 1 (half_pos hδ₁))).and (tnb_small (C + 1) hδ₂)).and
      (tnb_small (C + 1) hδ₃)).exists
    obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    exact ⟨ε, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [one_mul] at hε1 hεr e1'
  obtain ⟨κ, hκC, hκi, hκd, hκf, hκn, hκe⟩ := hκ ε hε hε1.le
  -- points of the collar
  have hcol : ∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z - u‖ ≤ ε ∧
      ‖κ z - (u, 0)‖ ≤ (C + 1) * ε ∧
      ‖fderiv ℝ κ z (Complex.I * z) - (Complex.I * u, 0)‖ ≤ (C + 1) * ε := by
    intro z hz1 hz2
    have hz : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz1; linarith
    have hu := tnbU_norm hz
    obtain ⟨k1, -, k3⟩ := hκn z hz1 hz2
    have h1 : ‖z - tnbU z‖ ≤ ε := by
      have : z - tnbU z = (‖z‖ - 1) • tnbU z := by rw [sub_smul, one_smul, tnbU_smul]
      rw [this, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hpair : ∀ a : ℂ, ‖((a, 0) : ℂ × ℝ)‖ = ‖a‖ := fun a => by simp [Prod.norm_def]
    refine ⟨tnbU z, hu, h1, ?_, ?_⟩
    · have : κ z - (tnbU z, 0) = (κ z - (z, 0)) + (z - tnbU z, 0) := by
        refine Prod.ext ?_ ?_ <;> simp
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [hpair]; linarith
    · have : fderiv ℝ κ z (Complex.I * z) - (Complex.I * tnbU z, 0) =
          (fderiv ℝ κ z (Complex.I * z) - (Complex.I * z, 0)) + (Complex.I * (z - tnbU z), 0) := by
        refine Prod.ext ?_ ?_ <;> simp [mul_sub]
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [hpair, norm_mul, Complex.norm_I, one_mul]; linarith
  have hSm : ∀ u : ℂ, ‖u‖ = 1 → ((u, 0) : ℂ × ℝ) ∈ S := fun u hu =>
    ⟨u, mem_sphere_zero_iff_norm.2 hu, rfl⟩
  have hucb : ∀ u : ℂ, ‖u‖ = 1 → u ∈ closedBall (0 : ℂ) 1 := fun u hu => by simp [hu]
  -- `G ∘ κ`
  have hfar : ∀ z : ℂ, ‖z‖ ≤ 1 - ε → G (κ z) = e z := fun z hz => by
    rw [hκf z hz]; exact hG0 z (by rw [mem_ball_zero_iff]; linarith)
  have hgood : ∀ z ∈ closedBall (0 : ℂ) 1, κ z ∈ U₀ := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    rcases le_total ‖z‖ (1 - ε) with h | h
    · rw [hκf z h]; exact (hth z hz (z, 0) (by simpa using hδ₀.le)).1
    · obtain ⟨u, hu, -, hk, -⟩ := hcol z h hz1
      exact (hth u (hucb u hu) _ (hk.trans e0.le)).1
  have hGκ : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ (G ∘ κ) z := fun z hz =>
    (hgood z hz).1.comp z hκC.contDiffAt
  obtain ⟨f, hfC, -, hfe⟩ := exists_contDiff_hasCompactSupport_eqOn_closedBall (G ∘ κ)
    fun z hz => (hGκ z hz).contDiffWithinAt
  have hfd : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ f z = (fderiv ℝ G (κ z)).comp (fderiv ℝ κ z) := by
    intro z hz
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
      uniqueDiffOn_convex (convex_closedBall _ _)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ z hz
    have h1 := (((hgood z hz).1.differentiableAt (by simp)).hasFDerivAt.comp z
      (hκC.differentiable (by simp) z).hasFDerivAt).hasFDerivWithinAt (s := closedBall (0 : ℂ) 1)
    have h2 := (hfC.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : ℂ) 1)
    exact hu.eq h2 (h1.congr hfe (hfe hz))
  have hfeq : ∀ z : ℂ, ‖z‖ < 1 - ε → f =ᶠ[𝓝 z] e := by
    intro z hz
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    have hw' : ‖w‖ < 1 - ε := hw
    rw [hfe (show w ∈ closedBall (0 : ℂ) 1 by rw [mem_closedBall_zero_iff]; linarith)]
    exact hfar w hw'.le
  refine ⟨f, min (ε / 2) δ₀, lt_min (half_pos hε) hδ₀, hfC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hfe hz]; exact (hgood z hz).2
  · -- injectivity
    have hmix : ∀ z w : ℂ, ‖z‖ ≤ 1 - ε → 1 - ε ≤ ‖w‖ → ‖w‖ ≤ 1 → G (κ z) = G (κ w) → z = w := by
      intro z w hz hw hw1 h
      obtain ⟨u, hu, -, hk, -⟩ := hcol w hw hw1
      by_cases hz1 : ‖z‖ ≤ 1 - δ₁ / 2
      · refine absurd ?_ (h₂ _ (hSm u hu) (κ w) (hk.trans_lt e2))
        rw [← h, hfar z hz]
        exact ⟨z, by simpa using hz1, rfl⟩
      · push_neg at hz1
        have hz0 : z ≠ 0 := by
          rintro rfl
          rw [norm_zero] at hz1
          have hw2 := (h₁ _ (hSm u hu) (κ w) (hk.trans_lt e1)).1
          have h0t : ((0 : ℂ), (0 : ℝ)) ∈ t :=
            (h₁ _ (hSm 1 (by simp)) (0, 0) (by simp [Prod.norm_def]; linarith)).1
          have : κ 0 = (0, 0) := hκf 0 (by rw [norm_zero]; linarith)
          rw [this] at h
          have h3 := htinj h0t hw2 h
          rw [← this] at h3
          have h4 := hκi h3
          rw [← h4, norm_zero] at hw
          linarith
        have h1 : ‖((z, 0) : ℂ × ℝ) - (tnbU z, 0)‖ < δ₁ := by
          have h2 : z - tnbU z = (‖z‖ - 1) • tnbU z := by rw [sub_smul, one_smul, tnbU_smul]
          have h3 : ((z, 0) : ℂ × ℝ) - (tnbU z, 0) = (z - tnbU z, 0) := by
            refine Prod.ext ?_ ?_ <;> simp
          rw [h3, h2]
          have h4 : ‖(‖z‖ - 1) • tnbU z‖ < δ₁ := by
            rw [norm_smul, tnbU_norm hz0, mul_one, Real.norm_eq_abs, abs_lt]
            constructor <;> linarith
          simpa [Prod.norm_def, hδ₁] using h4
        have hz2 := (h₁ _ (hSm _ (tnbU_norm hz0)) (z, 0) h1).1
        have hw2 := (h₁ _ (hSm u hu) (κ w) (hk.trans_lt e1)).1
        have h5 := h
        rw [hκf z hz] at h5
        have h6 := htinj hz2 hw2 h5
        rw [← hκf z hz] at h6
        exact hκi h6
    intro z hz w hw h
    rw [hfe hz, hfe hw] at h
    change G (κ z) = G (κ w) at h
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hw1 : ‖w‖ ≤ 1 := by simpa using hw
    rcases le_total ‖z‖ (1 - ε) with h1 | h1 <;> rcases le_total ‖w‖ (1 - ε) with h2 | h2
    · rw [hfar z h1, hfar w h2] at h
      exact he.2.2.2.1 (hsub hz) (hsub hw) h
    · exact hmix z w h1 h2 hw1 h
    · exact (hmix w z h2 h1 hz1 h.symm).symm
    · obtain ⟨u, hu, -, hk, -⟩ := hcol z h1 hz1
      obtain ⟨u', hu', -, hk', -⟩ := hcol w h2 hw1
      exact hκi (htinj (h₁ _ (hSm u hu) _ (hk.trans_lt e1)).1
        (h₁ _ (hSm u' hu') _ (hk'.trans_lt e1)).1 h)
  · intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    rcases lt_or_ge ‖z‖ (1 - ε) with h | h
    · rw [(hfeq z h).fderiv_eq]; exact he.2.2.2.2 z (hsub hz)
    · obtain ⟨u, hu, -, hk, -⟩ := hcol z h hz1
      rw [hfd z hz]
      exact (h₁ _ (hSm u hu) _ (hk.trans_lt e1)).2.comp (hκd z)
  · intro z hz
    exact hfeq z (by linarith)
  · intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    rcases lt_or_ge ‖z‖ (1 - ε) with h | h
    · exact Or.inl (hfeq z h)
    · right
      obtain ⟨u, hu, -, hk, hk'⟩ := hcol z h hz1
      rw [hfd z hz, hfe hz]
      refine h₃ _ ⟨u, mem_sphere_zero_iff_norm.2 hu, rfl⟩
        (κ z, fderiv ℝ κ z (Complex.I * z)) ?_
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact max_lt (hk.trans_lt e3) (hk'.trans_lt e3)
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    rw [hfe (sphere_subset_closedBall hz)]
    have h := hκe z hz1 0 (by rw [abs_zero]; linarith)
    simp only [sub_zero, one_smul, zero_mul] at h
    change G (κ z) = e z
    rw [h]; exact hG0 z (hsp z hz1)
  · -- area
    have hpt : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal (omega0 (ds f z) (dt f z)) ≤
        ENNReal.ofReal (omega0 (ds e z) (dt e z)) +
          (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - ε)).indicator (fun _ => ENNReal.ofReal A) z := by
      intro z hz
      have hz1 : ‖z‖ < 1 := by simpa using hz
      rcases lt_or_ge ‖z‖ (1 - ε) with h | h
      · have h1 : ds f z = ds e z := by unfold ds; rw [(hfeq z h).fderiv_eq]
        have h2 : dt f z = dt e z := by unfold dt; rw [(hfeq z h).fderiv_eq]
        rw [h1, h2]; exact le_self_add
      · have hmem : z ∈ ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - ε) :=
          ⟨hz, by rw [mem_ball_zero_iff, not_lt]; exact h⟩
        rw [indicator_of_mem hmem]
        refine (ENNReal.ofReal_le_ofReal ?_).trans le_add_self
        obtain ⟨u, hu, -, hk, -⟩ := hcol z h hz1.le
        have hb : ‖fderiv ℝ f z‖ ≤ M * C := by
          rw [hfd z (ball_subset_closedBall hz)]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul (hth u (hucb u hu) _ (hk.trans e0.le)).2 (hκn z h hz1.le).2.1
            (norm_nonneg _) hM0
        have h1 : ‖ds f z‖ ≤ M * C := by
          have := ContinuousLinearMap.le_of_opNorm_le _ hb (1 : ℂ)
          simpa [ds] using this
        have h2 : ‖dt f z‖ ≤ M * C := by
          have := ContinuousLinearMap.le_of_opNorm_le _ hb Complex.I
          simpa [dt] using this
        rw [← tnbW_apply]
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
        rw [hAdef, pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          (ContinuousLinearMap.opNorm_nonneg _)
    have hmeas : MeasurableSet (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - ε)) :=
      measurableSet_ball.diff measurableSet_ball
    have h1 : diskArea f ≤ diskArea e +
        ENNReal.ofReal A * volume (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - ε)) := by
      unfold diskArea
      refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
      rw [lintegral_add_right _ (measurable_const.indicator hmeas)]
      refine add_le_add le_rfl ?_
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator hmeas, setLIntegral_const]
    refine h1.trans_lt (ENNReal.add_lt_add_left harea.ne ?_)
    refine (mul_le_mul_right (tnb_collar_volume hε hε1.le) _).trans_lt ?_
    rw [← ENNReal.ofReal_mul hA0, ENNReal.ofReal_lt_ofReal_iff hη]
    linarith
  · intro u hu q hq hq1
    have hq2 : q ≤ ε / 2 := hq1.trans (min_le_left _ _)
    have hz : (1 - q) • u ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    rw [hfe hz]
    change G (κ _) = _
    rw [hκe u hu q (by rwa [abs_of_nonneg hq])]
  · intro u hu p hp
    exact (hth u (hucb u hu) p (hp.trans (min_le_right _ _))).1


end TNBD2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e N : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hind : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ (v : ℂ) (s : ℝ),
      fderiv ℝ e ζ v + s • N ζ = 0 → v = 0 ∧ s = 0)
    (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (r₀ : ℝ) (hr₀ : r₀ < 1) (η : ℝ) (hη : 0 < η)
    (harea : diskArea e < ⊤) :
    ∃ (f : ℂ → V 1) (q₀ : ℝ), 0 < q₀ ∧ ContDiff ℝ ∞ f ∧
      Set.MapsTo f (closedBall 0 1) (energySurface H) ∧ Set.InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) ∧
      (∀ z, ‖z‖ ≤ r₀ → f =ᶠ[𝓝 z] e) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f =ᶠ[𝓝 z] e ∨
        0 < liouville (f z) (fderiv ℝ f z (Complex.I * z))) ∧
      Set.EqOn f e (sphere 0 1) ∧ diskArea f < diskArea e + ENNReal.ofReal η ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, 0 ≤ q → q ≤ q₀ → f ((1 - q) • u) =
        proj H (e ((1 - q * Real.cos (Θ u)) • u) +
          (q * Real.sin (Θ u)) • N ((1 - q * Real.cos (Θ u)) • u))) ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
        ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => proj H (e p.1 + p.2 • N p.1)) p ∧
          H (proj H (e p.1 + p.2 • N p.1)) = 1) :=
  tnbd_main H hH e N ρ he hN hNT hpos hind Θ hΘ r₀ hr₀ η hη harea

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A disk `e` in `S` can be changed in a thin collar so that, close to the unit circle, it leaves its boundary
in the direction obtained from the inward direction by the rotation `Θ` towards the transverse field `N`. The
new disk is embedded, has almost the same area and has no new zeros of the characteristic field. -/
theorem exists_embedded_disk_rotated_collar (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e N : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
    (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hind : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ (v : ℂ) (s : ℝ),
      fderiv ℝ e ζ v + s • N ζ = 0 → v = 0 ∧ s = 0)
    (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (r₀ : ℝ) (hr₀ : r₀ < 1) (η : ℝ) (hη : 0 < η)
    (harea : diskArea e < ⊤) :
    ∃ (f : ℂ → V 1) (q₀ : ℝ), 0 < q₀ ∧ ContDiff ℝ ∞ f ∧
      Set.MapsTo f (closedBall 0 1) (energySurface H) ∧ Set.InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) ∧
      (∀ z, ‖z‖ ≤ r₀ → f =ᶠ[𝓝 z] e) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f =ᶠ[𝓝 z] e ∨
        0 < liouville (f z) (fderiv ℝ f z (Complex.I * z))) ∧
      Set.EqOn f e (sphere 0 1) ∧ diskArea f < diskArea e + ENNReal.ofReal η ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, 0 ≤ q → q ≤ q₀ → f ((1 - q) • u) =
        proj H (e ((1 - q * Real.cos (Θ u)) • u) +
          (q * Real.sin (Θ u)) • N ((1 - q * Real.cos (Θ u)) • u))) ∧
      (∀ u : ℂ, ‖u‖ = 1 → ∀ p : ℂ × ℝ, ‖p - (u, 0)‖ ≤ q₀ →
        ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => proj H (e p.1 + p.2 • N p.1)) p ∧
          H (proj H (e p.1 + p.2 • N p.1)) = 1) := by
  first
  | exact _root_.solution H hH e N ρ he hN hNT hpos hind Θ hΘ r₀ hr₀ η hη harea
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
