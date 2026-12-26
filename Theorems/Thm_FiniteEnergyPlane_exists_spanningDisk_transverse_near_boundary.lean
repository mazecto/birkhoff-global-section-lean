import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Definitions.Def_FiniteEnergyPlane_Compactness
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_xiCoordC_charField_eq_sum
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_diskArea_lt_top
import Theorems.Thm_FiniteEnergyPlane_exists_isEmbeddedDisk_eqOn_closedBall
import Theorems.Thm_FiniteEnergyPlane_exists_boundary_angle_hamiltonian_orbit
import Theorems.Thm_FiniteEnergyPlane_exists_angle_omega0_linearized_neg
import Theorems.Thm_FiniteEnergyPlane_exists_embedded_disk_rotated_collar
import Theorems.Thm_FiniteEnergyPlane_omega0_fderiv_eq_zero_of_reeb_mem_range
import Theorems.Thm_FiniteEnergyPlane_exists_omega0_polar_neg_of_boundary
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_inverse_add_one
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic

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

private theorem tnbW_self (u : V 1) : tnbW u u = 0 := by have := tnbW_anti u u; linarith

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

/-- The global frame of `ξ`. -/
private noncomputable def tnbE1 (H : V 1 → ℝ) (y : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))

/-- The global frame of `ξ`. -/
private noncomputable def tnbE2 (H : V 1 → ℝ) (y : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))

private theorem tnb_xiCoordC (H : V 1 → ℝ) (y v : V 1) :
    xiCoordC H y v = ⟨tnbW v (tnbE2 H y), tnbW (tnbE1 H y) v⟩ := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; rfl

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl

private theorem tnb_frame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V 1) (hy : H y = 1) :
    fderiv ℝ H y (tnbE1 H y) = 0 ∧ fderiv ℝ H y (tnbE2 H y) = 0 ∧
      tnbW (tnbE1 H y) (tnbE2 H y) = 1 ∧ tnbW y (tnbE1 H y) = 0 ∧ tnbW y (tnbE2 H y) = 0 ∧
      ContDiffAt ℝ ∞ (tnbE1 H) y ∧ ContDiffAt ℝ ∞ (tnbE2 H) y := by
  obtain ⟨h1, h2, h3⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1
  have hpos := hH.2.2 y hy
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩ := h3 y hpos
  have hop : {y : V 1 | 0 < fderiv ℝ H y y} ∈ 𝓝 y :=
    (isOpen_lt continuous_const ((hH.1.continuous_fderiv (by simp)).clm_apply
      continuous_id)).mem_nhds hpos
  rw [tnb_liouville] at a1 b1
  exact ⟨a2, b2, by rw [tnbW_apply]; exact c, by
      have h : tnbW y (tnbE1 H y) / 2 = 0 := a1
      linarith, by
      have h : tnbW y (tnbE2 H y) / 2 = 0 := b1
      linarith,
    h1.contDiffAt hop, h2.contDiffAt hop⟩


end TNBB

section TNBB3

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4 hamiltonianVectorField)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def tnbOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem tnb_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    hamiltonianVectorField (fun z => H (ofR4 z)) x = toR4 (hamVF H (ofR4 x)) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (tnbOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x tnbOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [toR4, hamVF, j0, grad]

/-- A slower angle function of winding one along an orbit of index at least `3`. -/
private theorem tnbb_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (himg : Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)))
    (hact : P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 1) = α s + 2 * π) ∧
      ∀ w : ℝ → V 1, Differentiable ℝ w →
        (∀ s, fderiv ℝ H (ofR4 (R.x (R.T * s))) (w s) = 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) ≠ 0) →
        (∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (w s) =
          (‖xiCoordC H (ofR4 (R.x (R.T * s))) (w s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) →
        ∀ s, tnbW (w s) (deriv w s -
          R.T • fderiv ℝ (hamVF H) (ofR4 (R.x (R.T * s))) (w s)) < 0 := by
  simpa only [tnbW_apply] using exists_angle_omega0_linearized_neg H hH P hcz R himg hact


end TNBB3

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
  exact exists_embedded_disk_rotated_collar H hH e N ρ he hN hNT hpos hind Θ hΘ r₀ hr₀ η hη harea


end TNBD2

section TNBE1

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4 Plane hamiltonianVectorField)

/-- The boundary of a spanning disk in Hamiltonian time. -/
private theorem tnbe_param (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (e : ℂ → V 1) (ρ : ℝ) (hsd : IsSpanningDisk H (Set.range P.x) e ρ) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (φ : ℝ → ℝ),
      Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)) ∧
      P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 1) = φ s + 2 * π) ∧
      ∀ s, e (Complex.exp ((φ s : ℂ) * Complex.I)) = ofR4 (R.x (R.T * s)) := by
  exact exists_boundary_angle_hamiltonian_orbit H hH P hP e ρ hsd

/-- The smooth inverse of an increasing lift of a circle map. -/
private theorem tnb_inverse (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ s, 0 < deriv ψ s)
    (hp : ∀ s, ψ (s + 1) = ψ s + 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ψ (χ t) = t) ∧ (∀ s, χ (ψ s) = s) ∧
      ∀ t, χ (t + 1) = χ t + 1 := by
  exact exists_contDiff_inverse_add_one ψ hψ hd hp

/-- A disk in `S` that is embedded on the closed unit disk extends slightly beyond it inside `S`. -/
private theorem tnb_extend (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (f : ℂ → V 1)
    (hf : ContDiff ℝ ∞ f) (hS : Set.MapsTo f (closedBall 0 1) (energySurface H))
    (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsEmbeddedDisk H e ρ ∧ Set.EqOn e f (closedBall 0 1) := by
  exact exists_isEmbeddedDisk_eqOn_closedBall H hH f hf hS hinj himm


end TNBE1

section TNBE2

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- If the Reeb field is tangent to a surface in `S`, then `ω₀` vanishes on the tangent plane. -/
private theorem tnb_reeb_tangent (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (f : ℂ → V 1) (z : ℂ)
    (hf : DifferentiableAt ℝ f z) (hS : ∀ᶠ w in 𝓝 z, H (f w) = 1)
    (hR : reeb H (f z) ∈ Set.range (fderiv ℝ f z)) (p q : ℂ) :
    tnbW (fderiv ℝ f z p) (fderiv ℝ f z q) = 0 := by
  rw [tnbW_apply]; exact omega0_fderiv_eq_zero_of_reeb_mem_range H hH f z hf hS hR p q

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
  simp only [tnbW_apply] at hneg ⊢
  exact exists_omega0_polar_neg_of_boundary H hH e N ρ he hN hNT q₀ hq₀ hreg c hcC hc1 hcp ϑ hϑC hϑp T hy W hW hneg


end TNBE2

section TNBE3

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem tnb_xi_lin (H : V 1 → ℝ) (y u v : V 1) (a b : ℝ) :
    xiCoordC H y (a • u + b • v) = a * xiCoordC H y u + b * xiCoordC H y v := by
  simp only [tnb_xiCoordC]
  apply Complex.ext <;> simp

private theorem tnb_xi_ham (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V 1) (hy : H y = 1) :
    xiCoordC H y (hamVF H y) = 0 := by
  obtain ⟨a1, a2, -⟩ := tnb_frame H hH y hy
  rw [tnb_xiCoordC, tnbW_ham, tnbW_anti _ (hamVF H y), tnbW_ham, a1, a2]
  apply Complex.ext <;> simp

private theorem tnb_dec (e : ℂ → V 1) (z v : ℂ) :
    fderiv ℝ e z v = v.re • ds e z + v.im • dt e z := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]; rfl

private theorem tnb_liou_lin (x u v : V 1) (a b : ℝ) :
    liouville x (a • u + b • v) = a * liouville x u + b * liouville x v := by
  simp only [tnb_liouville, map_add, map_smul, smul_eq_mul]; ring

/-- The characteristic field in the basis `z, iz` at a point of the unit circle. -/
private theorem tnb_char (e : ℂ → V 1) {z : ℂ} (hz : ‖z‖ = 1) : charField e z =
    liouville (e z) (fderiv ℝ e z (Complex.I * z)) • z -
      liouville (e z) (fderiv ℝ e z z) • (Complex.I * z) := by
  have hn2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this; nlinarith
  rw [tnb_dec e z z, tnb_dec e z (Complex.I * z), tnb_liou_lin, tnb_liou_lin]
  apply Complex.ext
  · simp only [charField, Complex.sub_re, Complex.smul_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, smul_eq_mul]
    linear_combination (-(liouville (e z) (dt e z))) * hn2
  · simp only [charField, Complex.sub_im, Complex.smul_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, smul_eq_mul]
    linear_combination (liouville (e z) (ds e z)) * hn2

private theorem tnb_char_ne (e : ℂ → V 1) {z : ℂ}
    (h : liouville (e z) (fderiv ℝ e z (Complex.I * z)) ≠ 0) : charField e z ≠ 0 := by
  intro h0
  apply h
  have h3 : liouville (e z) (dt e z) = 0 := by
    have := congrArg Complex.re h0; simpa [charField] using this
  have h4 : liouville (e z) (ds e z) = 0 := by
    have := congrArg Complex.im h0; simpa [charField] using this
  rw [tnb_dec, tnb_liou_lin, h3, h4]; ring

private theorem tnb_charField_congr (e f : ℂ → V 1) (z : ℂ) (h : e z = f z)
    (hd : fderiv ℝ e z = fderiv ℝ f z) : charField e z = charField f z := by
  unfold charField ds dt; rw [h, hd]

private theorem tnb_fderiv_eqOn {f g : ℂ → V 1} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Set.EqOn f g (closedBall 0 1)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    fderiv ℝ f z = fderiv ℝ g z := by
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ z hz
  exact hu.eq (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
    ((hg.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt.congr h (h hz))

/-- From a disk on the closed unit disk to a spanning disk. -/
private theorem tnbe_finish (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (C : Set (V 1))
    (e f : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H C e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hfC : ContDiff ℝ ∞ f)
    (hS : Set.MapsTo f (closedBall 0 1) (energySurface H)) (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z))
    (hnear : f =ᶠ[𝓝 z₀] e)
    (halt : ∀ z ∈ closedBall (0 : ℂ) 1, f =ᶠ[𝓝 z] e ∨
      0 < liouville (f z) (fderiv ℝ f z (Complex.I * z)))
    (hsph : Set.EqOn f e (sphere 0 1)) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ), IsSpanningDisk H C e' ρ' ∧ HasNicelyEllipticPoint e' z₀ ρ' ∧
      diskArea e' = diskArea f ∧ ∀ z ∈ ball (0 : ℂ) 1, e' z = f z ∧ fderiv ℝ e' z = fderiv ℝ f z := by
  obtain ⟨e', ρ₁, he', heq⟩ := tnb_extend H hH f hfC hS hinj himm
  obtain ⟨heC, hρ1, hmaps, hinj', himm'⟩ := id he'
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ e' z = fderiv ℝ f z := fun z hz =>
    tnb_fderiv_eqOn heC hfC heq hz
  have hch : ∀ z ∈ closedBall (0 : ℂ) 1, charField e' z = charField f z := fun z hz =>
    tnb_charField_congr _ _ z (heq hz) (hd z hz)
  have hρ : 1 < ρ := he.1.2.1
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, charField e' z = 0 ↔ z = z₀ := by
    intro z hz
    rw [hch z hz]
    rcases halt z hz with h | h
    · rw [tnb_charField_congr f e z h.self_of_nhds h.fderiv_eq]
      exact hz₀.2.1 z (hsub hz)
    · refine ⟨fun h0 => absurd h0 (tnb_char_ne f h.ne'), ?_⟩
      rintro rfl
      rw [tnb_charField_congr f e z hnear.self_of_nhds hnear.fderiv_eq]
      exact (hz₀.2.1 z (hsub hz)).2 rfl
  have hposf : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e' z) (fderiv ℝ e' z (Complex.I * z)) := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    rw [heq hz', hd z hz']
    rcases halt z hz' with h | h
    · rw [h.self_of_nhds, h.fderiv_eq]; exact he.2.2 z hz
    · exact h
  obtain ⟨δ, hδ, hδ'⟩ := tnb_thick (isCompact_sphere (0 : ℂ) 1) (U := {z | charField e' z ≠ 0})
    (fun z hz => (contDiff_charField e' heC).continuous.continuousAt.eventually_ne
      (tnb_char_ne e' (hposf z hz).ne'))
  set ρ' := min ρ₁ (1 + δ) with hρ'
  have hρ'1 : 1 < ρ' := lt_min hρ1 (by linarith)
  have hsub' : ball (0 : ℂ) ρ' ⊆ ball 0 ρ₁ := ball_subset_ball (min_le_left _ _)
  have hz1 : z₀ ∈ ball (0 : ℂ) 1 := hz₀.1
  have hev : charField e' =ᶠ[𝓝 z₀] charField e := by
    filter_upwards [hnear.eventually_nhds, isOpen_ball.mem_nhds hz1] with w hw hw1
    rw [hch w (ball_subset_closedBall hw1)]
    have hw' : f =ᶠ[𝓝 w] e := hw
    exact tnb_charField_congr f e w hw'.self_of_nhds hw'.fderiv_eq
  refine ⟨e', ρ', ⟨⟨heC, hρ'1, hmaps.mono_left hsub', hinj'.mono hsub',
    fun z hz => himm' z (hsub' hz)⟩, ?_, hposf⟩, ⟨hz1, ?_, ?_⟩, ?_, ?_⟩
  · rw [← he.2.1]
    exact Set.image_congr fun z hz => (heq (sphere_subset_closedBall hz)).trans (hsph hz)
  · intro z hz
    by_cases h : ‖z‖ ≤ 1
    · exact hcb z (by simpa using h)
    · push_neg at h
      have hzb : ‖z‖ < 1 + δ := (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
      have hzne : z ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
      refine ⟨fun h0 => absurd h0 (hδ' (tnbU z) (by simp [tnbU_norm hzne]) z ?_), ?_⟩
      · have h1 : z - tnbU z = (‖z‖ - 1) • tnbU z := by rw [sub_smul, one_smul, tnbU_smul]
        rw [h1, norm_smul, tnbU_norm hzne, mul_one, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      · rintro rfl
        have := mem_ball_zero_iff.1 hz1; linarith
  · rw [hev.fderiv_eq]; exact hz₀.2.2
  · unfold diskArea
    refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp only [ds, dt, hd z (ball_subset_closedBall hz)]
  · intro z hz
    exact ⟨heq (ball_subset_closedBall hz), hd z (ball_subset_closedBall hz)⟩

private theorem tnb_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (η : ℝ) (hη : 0 < η) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < diskArea e + ENNReal.ofReal η ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) := by
  obtain ⟨heE, -, hpos⟩ := id he
  obtain ⟨heC, hρ1, hmaps, hinj, himm⟩ := id heE
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  obtain ⟨R, φ, hrange, hact, hφC, hφ', hφp, hec⟩ := tnbe_param H hH P hP e ρ he
  obtain ⟨α, hαC, hαp, hα⟩ := tnbb_main H hH P hcz R hrange hact
  -- the boundary loop
  set c : ℝ → ℂ := fun s => Complex.exp ((φ s : ℂ) * Complex.I) with hc
  have hc1 : ∀ s, ‖c s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I _
  have hcs : ∀ s, c s ∈ sphere (0 : ℂ) 1 := fun s => mem_sphere_zero_iff_norm.2 (hc1 s)
  have hcb : ∀ s, c s ∈ ball (0 : ℂ) ρ := fun s => hsub (sphere_subset_closedBall (hcs s))
  have hcC : ContDiff ℝ ∞ c := ((Complex.ofRealCLM.contDiff.comp hφC).mul contDiff_const).cexp
  have hcp : ∀ s, c (s + 1) = c s := fun s => by
    simp only [hc, hφp]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcd : ∀ s, HasDerivAt c (deriv φ s • (Complex.I * c s)) s := by
    intro s
    refine (((hφC.differentiable (by simp) s).hasDerivAt.ofReal_comp.mul_const
      Complex.I).cexp).congr_deriv ?_
    simp only [Complex.real_smul, hc]; ring
  have hy : ∀ s, HasDerivAt (fun s => e (c s)) (R.T • hamVF H (e (c s))) s := by
    intro s
    have h3 : HasDerivAt (fun s : ℝ => R.T * s) R.T s := by
      simpa using (hasDerivAt_id s).const_mul R.T
    have h5 := tnbOf.hasFDerivAt.comp_hasDerivAt s ((R.trajectory.1 (R.T * s)).scomp s h3)
    rw [map_smul, tnb_hvf H hH.1] at h5
    rw [show (fun s => e (c s)) = fun s => ofR4 (R.x (R.T * s)) from funext hec, hec s]
    exact h5
  have hvel : ∀ s, deriv φ s • fderiv ℝ e (c s) (Complex.I * c s) = R.T • hamVF H (e (c s)) := by
    intro s
    have h1 := (heC.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt s (hcd s)
    rw [map_smul] at h1
    exact h1.unique (hy s)
  -- parametrization of the circle
  have hπ := Real.pi_pos
  obtain ⟨χ, hχC, hψχ, hχψ, hχp⟩ := tnb_inverse (fun s => φ s / (2 * π)) (hφC.div_const _)
    (fun s => by rw [deriv_div_const]; exact div_pos (hφ' s) (by positivity))
    (fun s => by rw [hφp]; field_simp)
  have hloop : ∀ t, ccwLoop 1 t = c (χ t) := by
    intro t
    have h1 : φ (χ t) = 2 * π * t := by
      have := hψχ t; field_simp at this; linarith
    simp only [hc, h1, ccwLoop]; simp
  have honto : ∀ z ∈ sphere (0 : ℂ) 1, ∃ s, c s = z := by
    intro z hz
    refine ⟨χ (Complex.arg z / (2 * π)), ?_⟩
    rw [← hloop]
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at this
    unfold ccwLoop
    rw [show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by field_simp]
    simpa using this
  -- the inward direction and the normal field
  let a : ℂ → ℂ := fun ζ => xiCoordC H (e ζ) (-fderiv ℝ e ζ ζ)
  let N : ℂ → V 1 := fun ζ => (-(a ζ).im) • tnbE1 H (e ζ) + (a ζ).re • tnbE2 H (e ζ)
  have hfr := fun ζ (hζ : ζ ∈ ball (0 : ℂ) ρ) => tnb_frame H hH (e ζ) (hmaps hζ)
  have hE1C : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ (fun ζ => tnbE1 H (e ζ)) ζ := fun ζ hζ =>
    (hfr ζ hζ).2.2.2.2.2.1.comp ζ heC.contDiffAt
  have hE2C : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ (fun ζ => tnbE2 H (e ζ)) ζ := fun ζ hζ =>
    (hfr ζ hζ).2.2.2.2.2.2.comp ζ heC.contDiffAt
  have haC : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ a ζ := by
    intro ζ hζ
    have h1 : ContDiffAt ℝ ∞ (fun ζ => -fderiv ℝ e ζ ζ) ζ :=
      (((heC.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id).neg).contDiffAt
    have h2 := (tnbW.contDiff.contDiffAt.comp ζ h1).clm_apply (hE2C ζ hζ)
    have h3 := (tnbW.contDiff.contDiffAt.comp ζ (hE1C ζ hζ)).clm_apply h1
    rw [show a = fun ζ => Complex.equivRealProdCLM.symm
      (tnbW (-fderiv ℝ e ζ ζ) (tnbE2 H (e ζ)), tnbW (tnbE1 H (e ζ)) (-fderiv ℝ e ζ ζ)) from
        funext fun ζ => tnb_xiCoordC _ _ _]
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp ζ (h2.prodMk h3)
  have hNC : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ := fun ζ hζ =>
    (((Complex.imCLM.contDiff.contDiffAt.comp ζ (haC ζ hζ)).neg).smul (hE1C ζ hζ)).add
      ((Complex.reCLM.contDiff.contDiffAt.comp ζ (haC ζ hζ)).smul (hE2C ζ hζ))
  have hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0 := by
    intro ζ hζ
    simp only [N, map_add, map_smul, (hfr ζ hζ).1, (hfr ζ hζ).2.1]; simp
  have hNx : ∀ ζ ∈ ball (0 : ℂ) ρ, xiCoordC H (e ζ) (N ζ) = Complex.I * a ζ := by
    intro ζ hζ
    have h1 := (hfr ζ hζ).2.2.1
    rw [tnb_xiCoordC]
    apply Complex.ext <;>
      simp only [N, map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, tnbW_self, h1] <;> simp
  have hxI : ∀ s, xiCoordC H (e (c s)) (fderiv ℝ e (c s) (Complex.I * c s)) = 0 := by
    intro s
    have h1 : fderiv ℝ e (c s) (Complex.I * c s) =
        ((deriv φ s)⁻¹ * R.T) • hamVF H (e (c s)) + (0 : ℝ) • (0 : V 1) := by
      rw [mul_smul, ← hvel, smul_smul, inv_mul_cancel₀ (hφ' s).ne', one_smul]; simp
    rw [h1, tnb_xi_lin, tnb_xi_ham H hH _ (hmaps (hcb s))]; simp
  have hxr : ∀ ζ, xiCoordC H (e ζ) (fderiv ℝ e ζ ζ) = -a ζ := by
    intro ζ
    have := tnb_xi_lin H (e ζ) (fderiv ℝ e ζ ζ) 0 (-1) 0
    simp only [neg_smul, one_smul, smul_zero, add_zero] at this
    simp only [a]; rw [this]; simp
  -- winding number
  have hwG : HasLoopWind (fun t => xiCoordC H (e (ccwLoop 1 t))
      (fderiv ℝ e (ccwLoop 1 t) (charField e (ccwLoop 1 t)))) 1 := by
    obtain ⟨hz1, hzz, x, y, hx, hy, htr, hdt⟩ := hz₀
    have htr' : charTrace e z₀ = x + y := htr
    have hdt' : charDet e z₀ = x * y := hdt
    have h := hasLoopWind_xiCoordC_charField_eq_sum H hH e ρ heE
      (fun z hz => tnb_char_ne e (hpos z hz).ne') {z₀}
      (by simpa using (mem_ball_zero_iff.1 hz1).le)
      (fun z hz => by rw [hzz z (hsub hz)]; simp)
      (fun z hz => by
        rw [Finset.mem_singleton.1 hz, hdt']; exact (mul_pos hx hy).ne')
    rw [Finset.sum_singleton, htr', hdt', sign_pos (add_pos hx hy), sign_pos (mul_pos hx hy)] at h
    simpa using h
  have hGa : ∀ t, xiCoordC H (e (ccwLoop 1 t))
      (fderiv ℝ e (ccwLoop 1 t) (charField e (ccwLoop 1 t))) =
      -((liouville (e (ccwLoop 1 t)) (fderiv ℝ e (ccwLoop 1 t) (Complex.I * ccwLoop 1 t)) : ℝ) : ℂ) *
        a (ccwLoop 1 t) := by
    intro t
    have h1 := hxI (χ t)
    have hn := hc1 (χ t)
    rw [← hloop] at h1 hn
    rw [tnb_char e hn, map_sub, map_smul, map_smul, sub_eq_add_neg, ← neg_smul, tnb_xi_lin, h1, hxr]
    ring
  have hLpos : ∀ t, 0 < liouville (e (ccwLoop 1 t))
      (fderiv ℝ e (ccwLoop 1 t) (Complex.I * ccwLoop 1 t)) := fun t => by
    rw [hloop]; exact hpos _ (hcs _)
  have hane : ∀ t, a (ccwLoop 1 t) ≠ 0 := by
    intro t h
    refine hwG.2.2.1 t ?_
    simp only
    rw [hGa, h, mul_zero]
  have hlC : ContDiff ℝ ∞ (ccwLoop 1) := by
    rw [show ccwLoop 1 = fun t => c (χ t) from funext hloop]; exact hcC.comp hχC
  have hlp : ∀ t, ccwLoop 1 (t + 1) = ccwLoop 1 t := fun t => by rw [hloop, hloop, hχp, hcp]
  have hbC : ContDiff ℝ ∞ fun t => a (ccwLoop 1 t) := contDiff_iff_contDiffAt.2 fun t =>
    (haC (ccwLoop 1 t) (by rw [hloop]; exact hcb _)).comp t hlC.contDiffAt
  obtain ⟨β, k, hβC, hβp, hβ, hβw⟩ := exists_contDiff_polar_of_periodic _ hbC
    (fun t => by simp only [hlp]) hane
  have hwa : HasLoopWind (fun t => a (ccwLoop 1 t)) 1 := by
    obtain ⟨-, -, -, θ, hθc, hθ, hθ1⟩ := hwG
    refine ⟨hbC.continuous, fun t => by simp only [hlp], hane, fun t => θ t + π,
      hθc.add continuous_const, fun t => ?_, by simpa using hθ1⟩
    have h1 := hθ t
    simp only at h1
    rw [hGa t] at h1
    set l := liouville (e (ccwLoop 1 t)) (fderiv ℝ e (ccwLoop 1 t) (Complex.I * ccwLoop 1 t))
    have hl : 0 < l := hLpos t
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hl.le] at h1
    have h2 : Complex.exp (((θ t + π : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((θ t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [h2]
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    apply mul_left_cancel₀ hl'
    push_cast at h1
    linear_combination -h1
  have hk : k = 1 := hasLoopWind_unique hβw hwa
  rw [hk] at hβp
  -- the twist angle
  obtain ⟨Θ, hΘC, hΘ⟩ := exists_contDiff_comp_ccwLoop_eq (fun t => α (χ t) - β t)
    ((hαC.comp hχC).sub hβC) (fun t => by
      simp only [hχp, hαp, hβp]; push_cast; ring)
  let ϑ : ℝ → ℝ := fun s => Θ (c s)
  have hcl : ∀ s, c s = ccwLoop 1 (φ s / (2 * π)) := fun s => by rw [hloop, hχψ]
  have hϑ : ∀ s, ϑ s = α s - β (φ s / (2 * π)) := fun s => by
    simp only [ϑ]; rw [hcl, hΘ, hχψ]
  have hpola : ∀ s, a (c s) =
      (‖a (c s)‖ : ℂ) * Complex.exp ((β (φ s / (2 * π)) : ℂ) * Complex.I) := fun s => by
    rw [hcl]; exact hβ _
  have hane' : ∀ s, a (c s) ≠ 0 := fun s => by rw [hcl]; exact hane _
  -- the first-order direction of the new disk
  let W : ℝ → V 1 := fun s =>
    Real.cos (ϑ s) • (-fderiv ℝ e (c s) (c s)) + Real.sin (ϑ s) • N (c s)
  have hϑC : ContDiff ℝ ∞ ϑ := hΘC.comp hcC
  have hWC : ContDiff ℝ ∞ W := by
    have h1 : ContDiff ℝ ∞ fun s => N (c s) := contDiff_iff_contDiffAt.2 fun s =>
      (hNC _ (hcb s)).comp s hcC.contDiffAt
    have h2 : ContDiff ℝ ∞ fun s => -fderiv ℝ e (c s) (c s) :=
      (((heC.fderiv_right (m := ∞) (by simp)).comp hcC).clm_apply hcC).neg
    exact ((Real.contDiff_cos.comp hϑC).smul h2).add ((Real.contDiff_sin.comp hϑC).smul h1)
  have hWx : ∀ s, xiCoordC H (e (c s)) (W s) =
      a (c s) * Complex.exp ((ϑ s : ℂ) * Complex.I) := by
    intro s
    simp only [W]
    rw [tnb_xi_lin, hNx _ (hcb s), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp only [a]; ring
  have heT : ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ v, fderiv ℝ H (e ζ) (fderiv ℝ e ζ v) = 0 := by
    intro ζ hζ v
    have h3 : (fderiv ℝ H (e ζ)).comp (fderiv ℝ e ζ) = 0 := by
      refine HasFDerivAt.unique (((hH.1.differentiable (by simp) (e ζ)).hasFDerivAt.comp ζ
        (heC.differentiable (by simp) ζ).hasFDerivAt).congr_of_eventuallyEq
        (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw using (hmaps hw).symm
    exact congrArg (fun L => L v) h3
  have hWneg : ∀ s, tnbW (W s) (deriv W s - R.T • fderiv ℝ (hamVF H) (e (c s)) (W s)) < 0 := by
    have hcoord : ∀ s, xiCoordC H (ofR4 (R.x (R.T * s))) (W s) =
        a (c s) * Complex.exp ((ϑ s : ℂ) * Complex.I) := fun s => by rw [← hec]; exact hWx s
    have h := hα W (hWC.differentiable (by simp))
      (fun s => by
        rw [← hec]
        change fderiv ℝ H (e (c s)) _ = 0
        simp only [W, map_add, map_smul, map_neg, heT _ (hcb s), hNT _ (hcb s)]; simp)
      (fun s => by rw [hcoord]; exact mul_ne_zero (hane' s) (Complex.exp_ne_zero _))
      (fun s => by
        rw [hcoord, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        conv_lhs => rw [hpola s]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        rw [hϑ]; push_cast; ring)
    intro s
    have := h s
    rw [← hec] at this
    exact this
  have hind : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ (v : ℂ) (s : ℝ),
      fderiv ℝ e ζ v + s • N ζ = 0 → v = 0 ∧ s = 0 := by
    intro ζ hζ v s h
    obtain ⟨r, rfl⟩ := honto ζ hζ
    have hc0 : c r ≠ 0 := Complex.exp_ne_zero _
    set p := v / c r with hp
    have hv : v = p.re • c r + p.im • (Complex.I * c r) := by
      have : v = p * c r := by rw [hp]; field_simp
      conv_lhs => rw [this, ← Complex.re_add_im p]
      simp only [Complex.real_smul]; ring
    have h1 := congrArg (xiCoordC H (e (c r))) h
    have h2 : xiCoordC H (e (c r)) (fderiv ℝ e (c r) v) = -(p.re : ℂ) * a (c r) := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, tnb_xi_lin, hxI, hxr]; ring
    have h3 : xiCoordC H (e (c r)) 0 = 0 := by
      have := tnb_xi_lin H (e (c r)) 0 0 0 0; simpa using this
    have h4 := tnb_xi_lin H (e (c r)) (fderiv ℝ e (c r) v) (N (c r)) 1 s
    rw [one_smul, h1, h3, h2, hNx _ (hcb r)] at h4
    have h5 : (-(p.re : ℂ) + s * Complex.I) * a (c r) = 0 := by
      push_cast at h4; linear_combination -h4
    have h6 := (mul_eq_zero.1 h5).resolve_right (hane' r)
    have h7 : p.re = 0 := by have := congrArg Complex.re h6; simpa using this
    have h8 : s = 0 := by have := congrArg Complex.im h6; simpa using this
    refine ⟨?_, h8⟩
    rw [h8, zero_smul, add_zero] at h
    exact himm _ (hcb r) (h.trans (map_zero _).symm)
  -- the new disk
  obtain ⟨f, q₀, hq₀, hfC, hfS, hfi, hfd, hfn, hfa, hfs, hfA, hfe, hreg⟩ :=
    tnbd_main H hH e N ρ heE hNC hNT hpos hind Θ hΘC ‖z₀‖ (mem_ball_zero_iff.1 hz₀.1) η hη
      (diskArea_lt_top e (heC.of_le (by exact_mod_cast le_top)))
  obtain ⟨e', ρ', he', hz', hA', heq⟩ := tnbe_finish H hH _ e f ρ he z₀ hz₀ hfC hfS hfi hfd
    (hfn z₀ le_rfl) hfa hfs
  obtain ⟨δ, hδ, hδq, hdens⟩ := tnbe_density H hH e N ρ heE hNC hNT q₀ hq₀ hreg c hcC hc1 hcp ϑ hϑC
    (fun s => by simp only [ϑ, hcp]) R.T hy W (fun s => rfl) hWneg
  refine ⟨e', ρ', z₀, he', hz', by rw [hA']; exact hfA, min δ 1, lt_min hδ one_pos,
    fun z hz1 hz2 hR => ?_⟩
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz2
  rw [(heq z hzb).1, (heq z hzb).2] at hR
  have hq1 : 1 - ‖z‖ < δ := by have := min_le_left δ 1; linarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz1
    have := min_le_right δ 1; linarith
  obtain ⟨s, hs⟩ := honto (tnbU z) (mem_sphere_zero_iff_norm.2 (tnbU_norm hz0))
  set q := 1 - ‖z‖ with hq
  have hq0 : 0 < q := by linarith
  have hzq : (1 - q) • c s = z := by rw [hs, hq, sub_sub_cancel, tnbU_smul]
  obtain ⟨hFd, hneg⟩ := hdens q hq0 hq1 s
  have hS' : ∀ᶠ w in 𝓝 z, H (f w) = 1 := by
    filter_upwards [isOpen_ball.mem_nhds hzb] with w hw using hfS (ball_subset_closedBall hw)
  have htan := tnb_reeb_tangent H hH f z (hfC.differentiable (by simp) z) hS' hR
  -- the chain rule in polar coordinates
  have hloc : tnbF H e N c ϑ =ᶠ[𝓝 (q, s)] fun x => f ((1 - x.1) • c x.2) := by
    have h1 : ∀ᶠ x in 𝓝 ((q, s) : ℝ × ℝ), x.1 ∈ Set.Ioo 0 q₀ :=
      continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds ⟨hq0, hq1.trans_le hδq⟩)
    filter_upwards [h1] with x hx
    exact (hfe (c x.2) (hc1 _) x.1 hx.1.le hx.2.le).symm
  have hpolar : HasFDerivAt (fun x : ℝ × ℝ => (1 - x.1) • c x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => (1 - x.1) • c x.2) (q, s)) (q, s) :=
    (((contDiff_const.sub contDiff_fst).smul (hcC.comp contDiff_snd) :
      ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) • c x.2).differentiable (by simp) _).hasFDerivAt
  have hfz : HasFDerivAt f (fderiv ℝ f z) ((fun x : ℝ × ℝ => (1 - x.1) • c x.2) (q, s)) := by
    simp only [hzq]; exact (hfC.differentiable (by simp) z).hasFDerivAt
  have hcomp := hfz.comp (q, s) hpolar
  have hfin : fderiv ℝ (tnbF H e N c ϑ) (q, s) = (fderiv ℝ f z).comp
      (fderiv ℝ (fun x : ℝ × ℝ => (1 - x.1) • c x.2) (q, s)) := by
    rw [hloc.fderiv_eq]; exact hcomp.fderiv
  rw [hfin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, htan] at hneg
  exact lt_irrefl _ hneg


end TNBE3

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (hnd : P.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (η : ℝ) (hη : 0 < η) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < diskArea e + ENNReal.ofReal η ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) :=
  tnb_main H hH P hP hcz e ρ he z₀ hz₀ η hη

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2012), Proposition 5.1. Let `P` be a prime nondegenerate periodic Reeb orbit of Conley–Zehnder index at
least `3` with a spanning disk whose characteristic field has exactly one zero, positive and nicely elliptic. There is such a
spanning disk, of area at most that of the given one plus any `η > 0`, to which the Reeb field is not tangent near the
unit circle, inside the open disk. -/
theorem exists_spanningDisk_transverse_near_boundary (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (hnd : P.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (η : ℝ) (hη : 0 < η) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < diskArea e + ENNReal.ofReal η ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) := by
  first
  | exact _root_.solution H hH P hP hnd hcz e ρ he z₀ hz₀ η hη
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
