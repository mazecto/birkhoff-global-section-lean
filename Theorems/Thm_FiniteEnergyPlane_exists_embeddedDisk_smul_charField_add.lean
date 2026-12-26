import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_aCoord_exp_smul
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_omega0_antisymm
import Theorems.Thm_FiniteEnergyPlane_omega0_fderiv_eq_zero_of_reeb_mem_range
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedDisk_charField_add_of_reeb_notMem_range

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem elm_ne_zero {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : H x = 1) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

private theorem elm_scale {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V n} (hy : y ≠ 0) :
    0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have h : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- `y = e^{2a} proj y`. -/
private theorem elm_eq_exp {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V n} (hy : y ≠ 0) :
    y = Real.exp (2 * aCoord H y) • proj H y := by
  have h := (elm_scale hH hy).1
  have : Real.exp (2 * aCoord H y) = (scaleToS H y)⁻¹ := by
    rw [aCoord, show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
      Real.exp_neg, Real.exp_log h]
  rw [this, proj, smul_smul, inv_mul_cancel₀ h.ne', one_smul]

private theorem elm_scale_one {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : H x = 1) : proj H x = x ∧ aCoord H x = 0 := by
  have h0 := elm_ne_zero hH hx
  have h := elm_scale hH h0
  have h1 : scaleToS H x = 1 := (hH.2.1 x h0).unique h ⟨one_pos, by rw [one_smul]; exact hx⟩
  exact ⟨by rw [proj, h1, one_smul], by rw [aCoord, h1]; simp⟩

/-- A smooth function that vanishes for `t ≤ 1/4`, is `t` for `t ≥ 1/2`, and takes the value `1` only at `1`. -/
private noncomputable def elmChi (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t - 1)

private theorem elmChi_contDiff : ContDiff ℝ ∞ elmChi :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private theorem elmChi_zero {t : ℝ} (h : t ≤ 1 / 4) : elmChi t = 0 := by
  rw [elmChi, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem elmChi_self {t : ℝ} (h : 1 / 2 ≤ t) : elmChi t = t := by
  rw [elmChi, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem elmChi_eq_one {t : ℝ} : elmChi t = 1 ↔ t = 1 := by
  constructor
  · intro h
    by_cases h2 : 1 / 2 ≤ t
    · rwa [elmChi_self h2] at h
    · by_cases h4 : t ≤ 1 / 4
      · rw [elmChi_zero h4] at h; norm_num at h
      · push_neg at h2 h4
        have h1 := Real.smoothTransition.le_one (4 * t - 1)
        have h3 := Real.smoothTransition.nonneg (4 * t - 1)
        rw [elmChi] at h
        nlinarith
  · rintro rfl; rw [elmChi_self (by norm_num)]

/-- Rescaling a star-shaped level by a positive function. -/
private theorem elm_level {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (F : V n → ℝ)
    (hF : ContDiff ℝ ∞ F) (m : ℝ) (hm : 0 < m) (hFm : ∀ y, m ≤ F y) :
    ∃ H' : V n → ℝ, IsStrictlyStarShapedLevel H' ∧
      ∀ x, H x = 1 → H' (Real.sqrt (F x) • x) = 1 := by
  classical
  set G : V n → ℝ := fun y => Real.exp (4 * aCoord H y) / F (proj H y) with hG
  have hFp : ∀ y, 0 < F y := fun y => hm.trans_le (hFm y)
  have hGp : ∀ y, 0 < G y := fun y => div_pos (Real.exp_pos _) (hFp _)
  have hGs : ∀ y : V n, y ≠ 0 → ∀ r : ℝ, 0 < r → G (r • y) = r ^ 2 * G y := by
    intro y hy r hr
    have h := proj_aCoord_exp_smul H hH (Real.log r / 2) y hy
    rw [show 2 * (Real.log r / 2) = Real.log r by ring, Real.exp_log hr] at h
    simp only [hG]
    rw [h.1, h.2, show 4 * (aCoord H y + Real.log r / 2) = 4 * aCoord H y + (Real.log r + Real.log r) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hr]
    ring
  set H' : V n → ℝ := fun y => if y = 0 then 0 else elmChi (G y) with hH'
  have hH'ne : ∀ y, y ≠ 0 → H' y = elmChi (G y) := fun y hy => by simp [hH', hy]
  -- the level stays away from the origin
  obtain ⟨c, hc, hcS⟩ : ∃ c > 0, ∀ x, H x = 1 → c ≤ ‖x‖ := by
    have h0 : H 0 ≠ 1 := fun h => elm_ne_zero hH h rfl
    obtain ⟨c, hc, h⟩ := Metric.eventually_nhds_iff.1 (hH.1.continuous.continuousAt.eventually_ne h0)
    refine ⟨c, hc, fun x hx => ?_⟩
    by_contra hcon
    exact h (by simpa using not_le.1 hcon) hx
  have hsmall : ∀ᶠ y in 𝓝 (0 : V n), H' y = 0 := by
    have hδ : 0 < c * Real.sqrt (m / 4) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : V n) hδ] with y hy
    by_cases h0 : y = 0
    · simp [hH', h0]
    rw [hH'ne y h0]
    apply elmChi_zero
    have h1 := hcS _ (show H (proj H y) = 1 from proj_mem_energySurface H hH y h0)
    have h2 : ‖y‖ = Real.exp (2 * aCoord H y) * ‖proj H y‖ := by
      conv_lhs => rw [elm_eq_exp hH h0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h3 : ‖y‖ < c * Real.sqrt (m / 4) := by simpa using hy
    have h4 : Real.exp (2 * aCoord H y) < Real.sqrt (m / 4) := by
      have := Real.exp_pos (2 * aCoord H y)
      by_contra hcon
      push_neg at hcon
      have h5 : Real.sqrt (m / 4) * c ≤ Real.exp (2 * aCoord H y) * ‖proj H y‖ :=
        mul_le_mul hcon h1 hc.le this.le
      linarith
    have h5 : Real.exp (4 * aCoord H y) ≤ m / 4 := by
      rw [show 4 * aCoord H y = 2 * aCoord H y + 2 * aCoord H y by ring, Real.exp_add]
      have h6 := Real.mul_self_sqrt (show 0 ≤ m / 4 by positivity)
      have h7 := Real.exp_pos (2 * aCoord H y)
      nlinarith [Real.sqrt_nonneg (m / 4)]
    simp only [hG]
    rw [div_le_iff₀ (hFp _)]
    linarith [hFm (proj H y)]
  have hsm : ContDiff ℝ ∞ H' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · rw [hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hsmall
    · have h := contDiffAt_aCoord_proj H hH y hy
      have hGc : ContDiffAt ℝ ∞ G y :=
        ((contDiffAt_const.mul h.1).exp).div (hF.contDiffAt.comp y h.2) (hFp _).ne'
      refine (elmChi_contDiff.contDiffAt.comp y hGc).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hy] with w hw
      exact hH'ne w hw
  refine ⟨H', ⟨hsm, fun u hu => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · have key : ∀ r : ℝ, 0 < r → (H' (r • u) = 1 ↔ r ^ 2 * G u = 1) := fun r hr => by
      rw [hH'ne _ (smul_ne_zero hr.ne' hu), elmChi_eq_one, hGs u hu r hr]
    have hs : 0 < Real.sqrt (G u) := Real.sqrt_pos.2 (hGp u)
    have hss := Real.sq_sqrt (hGp u).le
    refine ⟨(Real.sqrt (G u))⁻¹, ⟨by positivity, (key _ (by positivity)).2 ?_⟩, fun r hr => ?_⟩
    · rw [inv_pow, hss, inv_mul_cancel₀ (hGp u).ne']
    · have h1 := (key r hr.1).1 hr.2
      rw [← hss, ← mul_pow] at h1
      have h2 : r * Real.sqrt (G u) = 1 := by
        have h3 : 0 < r * Real.sqrt (G u) := mul_pos hr.1 hs
        nlinarith
      exact eq_inv_of_mul_eq_one_left h2
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp [hH'] at hx
    have hG1 : G x = 1 := by rwa [hH'ne x hx0, elmChi_eq_one] at hx
    have h1 : HasDerivAt (fun r : ℝ => H' (r • x)) (fderiv ℝ H' x x) 1 := by
      have h2 : HasDerivAt (fun r : ℝ => r • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      have h3 : HasFDerivAt H' (fderiv ℝ H' x) ((1 : ℝ) • x) := by
        rw [one_smul]; exact (hsm.differentiable (by simp) x).hasFDerivAt
      exact h3.comp_hasDerivAt 1 h2
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2) 2 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have h3 : (fun r : ℝ => H' (r • x)) =ᶠ[𝓝 1] fun r => r ^ 2 := by
      filter_upwards [lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with r hr
      have hr0 : 0 < r := by linarith
      rw [hH'ne _ (smul_ne_zero hr0.ne' hx0), hGs x hx0 r hr0, hG1, mul_one, elmChi_self (by nlinarith)]
    rw [h1.unique (h2.congr_of_eventuallyEq h3)]
    norm_num
  · have hx0 := elm_ne_zero hH hx
    have hs : 0 < Real.sqrt (F x) := Real.sqrt_pos.2 (hFp x)
    have h1 := elm_scale_one hH hx
    rw [hH'ne _ (smul_ne_zero hs.ne' hx0), hGs x hx0 _ hs, elmChi_eq_one, Real.sq_sqrt (hFp x).le]
    simp only [hG]
    rw [h1.1, h1.2]
    simp [(hFp x).ne']

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem elm_liou_smul_smul (x v : V 1) (a b c : ℝ) :
    liouville (a • x) (b • v + c • x) = a * b * liouville x v := by
  have h0 : omega0 x x = 0 := by
    have := omega0_antisymm x x
    linarith
  have hj : ∀ k, j0 (a • x) k = a * j0 x k := by
    intro k
    simp only [j0, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have h1 : omega0 (a • x) (b • v + c • x) = a * b * omega0 x v + a * c * omega0 x x := by
    simp only [omega0, dot, hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [liouville, liouville, h1, h0]
  ring

private theorem elm_fderiv_radial {f f' : ℂ → V 1} {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hf : DifferentiableAt ℝ f z) (h : f' =ᶠ[𝓝 z] fun w => g w • f w) (w : ℂ) :
    fderiv ℝ f' z w = g z • fderiv ℝ f z w + fderiv ℝ g z w • f z := by
  have h1 : HasFDerivAt (fun w => g w • f w) (g z • fderiv ℝ f z + (fderiv ℝ g z).smulRight (f z)) z :=
    hg.hasFDerivAt.smul hf.hasFDerivAt
  rw [h.fderiv_eq, h1.fderiv]
  simp

private theorem elm_charField_radial {f f' : ℂ → V 1} {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hf : DifferentiableAt ℝ f z) (h : f' =ᶠ[𝓝 z] fun w => g w • f w) :
    charField f' z = (g z ^ 2) • charField f z := by
  have h1 : f' z = g z • f z := h.eq_of_nhds
  apply Complex.ext
  · simp only [charField, dt, Complex.smul_re, smul_eq_mul]
    rw [elm_fderiv_radial hg hf h, h1, elm_liou_smul_smul]; ring
  · simp only [charField, ds, Complex.smul_im, smul_eq_mul]
    rw [elm_fderiv_radial hg hf h, h1, elm_liou_smul_smul]; ring

/-- Radial multiples of embedded disks. -/
private theorem elm_embedded_radial {H H' : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {f f' : ℂ → V 1}
    {R : ℝ} (hf : IsEmbeddedDisk H f R) (hf' : ContDiff ℝ ∞ f') (g : ℂ → ℝ)
    (hg : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℝ g z ∧ 0 < g z ∧ f' z = g z • f z)
    (hm : ∀ z ∈ ball (0 : ℂ) R, H' (f' z) = 1) : IsEmbeddedDisk H' f' R := by
  obtain ⟨hs, hR, hmap, hinj, hdinj⟩ := hf
  refine ⟨hf', hR, hm, fun z hz w hw hzw => ?_, fun z hz => ?_⟩
  · obtain ⟨-, gz, ez⟩ := hg z hz
    obtain ⟨-, gw, ew⟩ := hg w hw
    have h1 : H (f z) = 1 := hmap hz
    have h2 : H (f w) = 1 := hmap hw
    have h3 : f z = ((g z)⁻¹ * g w) • f w := by
      rw [mul_smul, ← ew, ← hzw, ez, smul_smul, inv_mul_cancel₀ gz.ne', one_smul]
    have h4 : (g z)⁻¹ * g w = 1 := (hH.2.1 (f w) (elm_ne_zero hH h2)).unique
      ⟨by positivity, by rw [← h3]; exact h1⟩ ⟨one_pos, by rw [one_smul]; exact h2⟩
    rw [h4, one_smul] at h3
    exact hinj hz hw h3
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hloc : f' =ᶠ[𝓝 z] fun w => g w • f w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hg w hw).2.2
    have hfd := hs.differentiable (by simp) z
    rw [elm_fderiv_radial (hg z hz).1 hfd hloc] at hv
    have h1 : H (f z) = 1 := hmap hz
    have h2 : fderiv ℝ H (f z) (fderiv ℝ f z v) = 0 := by
      have e1 : (H ∘ f) =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hmap hw
      have e2 := e1.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp z (hH.1.differentiable (by simp) _) hfd] at e2
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) e2
      simpa using this
    have h3 := congrArg (fderiv ℝ H (f z)) hv
    rw [map_add, map_smul, map_smul, h2, map_zero, smul_zero, zero_add, smul_eq_mul] at h3
    have h4 : fderiv ℝ g z v = 0 := (mul_eq_zero.1 h3).resolve_right (hH.2.2 _ h1).ne'
    rw [h4, zero_smul, add_zero] at hv
    have h5 := (smul_eq_zero.1 hv).resolve_left (hg z hz).2.1.ne'
    exact (injective_iff_map_eq_zero _).1 (hdinj z hz) v h5

private theorem exists_embeddedDisk_smul_charField_add_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsEmbeddedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
  classical
  obtain ⟨hes, hρ1, hmap, hinj, hdinj⟩ := id he
  set R := (r + ρ) / 2 with hR
  have hrR : r < R := by rw [hR]; linarith
  have hRρ : R < ρ := by rw [hR]; linarith
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  obtain ⟨p, hp, hpc, hpe⟩ := exists_contDiff_hasCompactSupport_leftInverse_of_injOn e hes
    (closedBall 0 R) (isCompact_closedBall _ _) (hinj.mono hsub) (fun c hc => hdinj c (hsub hc))
  have hcr : IsCompact (Set.range p) := hpc.isCompact_range hp.continuous
  obtain ⟨m₀, -, hm₀⟩ := hcr.exists_isMinOn (Set.range_nonempty p) hW.continuous.continuousOn
  obtain ⟨H₂, hH₂, hH₂l⟩ := elm_level H hH (fun y => W (p y)) (hW.comp hp) (W m₀) (hW0 _)
    (fun y => hm₀ ⟨y, rfl⟩)
  set e₂ : ℂ → V 1 := fun z => Real.sqrt (W z) • e z with he₂
  have hsq : ContDiff ℝ ∞ fun z => Real.sqrt (W z) := hW.sqrt fun z => (hW0 z).ne'
  have he₂s : ContDiff ℝ ∞ e₂ := hsq.smul hes
  have heR : IsEmbeddedDisk H e R := ⟨hes, by linarith, hmap.mono_left (ball_subset_ball hRρ.le),
    hinj.mono (ball_subset_ball hRρ.le), fun z hz => hdinj z (ball_subset_ball hRρ.le hz)⟩
  have he₂e : IsEmbeddedDisk H₂ e₂ R := by
    refine elm_embedded_radial hH heR he₂s (fun z => Real.sqrt (W z)) (fun z _ =>
      ⟨hsq.differentiable (by simp) z, Real.sqrt_pos.2 (hW0 z), rfl⟩) fun z hz => ?_
    have := hH₂l (e z) (heR.2.2.1 hz)
    simpa only [hpe z (ball_subset_closedBall hz)] using this
  have hch : charField e₂ = fun z => W z • charField e z := by
    funext z
    rw [elm_charField_radial (hsq.differentiable (by simp) z) (hes.differentiable (by simp) z)
      (Eventually.of_forall fun _ => rfl), Real.sq_sqrt (hW0 z).le]
  have htr : ∀ z ∈ K, reeb H₂ (e₂ z) ∉ Set.range (fderiv ℝ e₂ z) := by
    intro z hz hmem
    apply hdiv z hz
    rw [← hch, charField_div_eq_omega0 e₂ he₂s]
    refine omega0_fderiv_eq_zero_of_reeb_mem_range H₂ hH₂ e₂ z (he₂s.differentiable (by simp) z) ?_ hmem _ _
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hrR.le (hKr hz))] with w hw using he₂e.2.2.1 hw
  obtain ⟨ε, hε, hpush⟩ := exists_embeddedDisk_charField_add_of_reeb_notMem_range H₂ hH₂ e₂ R r he₂e hr hrR
    K hK hKr htr
  refine ⟨ε, hε, fun h hh hsupp hhε => ?_⟩
  obtain ⟨e₃, he₃, hoff, -, hch₃, -, -⟩ := hpush h hh hsupp hhε
  have hne : ∀ z ∈ ball (0 : ℂ) r, e₃ z ≠ 0 := fun z hz => elm_ne_zero hH₂ (he₃.2.2.1 hz)
  set e' : ℂ → V 1 := fun z => if z ∈ K then proj H (e₃ z) else e z with he'
  have hin : ∀ z ∈ ball (0 : ℂ) r, e' z = proj H (e₃ z) := by
    intro z hz
    by_cases hzK : z ∈ K
    · simp [he', hzK]
    · simp only [he', hzK, if_false]
      rw [hoff z hzK]
      exact (proj_smul_eq_of_mem_energySurface H hH (e z) (hmap (ball_subset_ball hrρ.le hz)) _
        (Real.sqrt_pos.2 (hW0 z))).symm
  have hloc : ∀ z ∉ K, e' =ᶠ[𝓝 z] e := by
    intro z hz
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact if_neg hw
  set g : ℂ → ℝ := fun z => Real.exp (-(2 * aCoord H (e₃ z))) with hg
  have hgd : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℝ g z := fun z hz =>
    ((((contDiffAt_aCoord_proj H hH _ (hne z hz)).1.comp z he₃.1.contDiffAt).differentiableAt
      (by simp)).const_mul 2).neg.exp
  have hge : ∀ z ∈ ball (0 : ℂ) r, e' z = g z • e₃ z := by
    intro z hz
    rw [hin z hz]
    conv_rhs => rw [elm_eq_exp hH (hne z hz)]
    rw [smul_smul, hg, ← Real.exp_add]
    simp
  have he's : ContDiff ℝ ∞ e' := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · refine ((contDiffAt_aCoord_proj H hH _ (hne z hz)).2.comp z he₃.1.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hin w hw
    · exact hes.contDiffAt.congr_of_eventuallyEq (hloc z fun h => hz (hKr h))
  refine ⟨e', fun z => g z ^ 2, elm_embedded_radial hH₂ he₃ he's g (fun z hz =>
    ⟨hgd z hz, Real.exp_pos _, hge z hz⟩) (fun z hz => ?_), hloc, fun z hz => ⟨by positivity, ?_⟩⟩
  · rw [hin z hz]; exact proj_mem_energySurface H hH _ (hne z hz)
  · rw [elm_charField_radial (hgd z hz) (he₃.1.differentiable (by simp) z)
      (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hge w hw), hch₃, hch]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsEmbeddedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) :=
  exists_embeddedDisk_smul_charField_add_aux H hH e ρ r he hr hrρ W hW hW0 K hK hKr hdiv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Realizing a rescaled and exactly perturbed characteristic field by a disk. Let `e` be an embedded disk of radius `ρ` in a strictly
star-shaped level, `1 < r < ρ`, `W > 0` a smooth function and `K` a compact subset of the open ball of radius `r` on which the divergence of
`W • charField e` has no zeros. There is `ε > 0` such that for every smooth `h` with support in `K` and `|h| < ε` there are an embedded disk
`e'` of radius `r`, equal to `e` near every point off `K`, and a function `g`, positive on the ball of radius `r`, with
`charField e' = g • (W • charField e + (∂ₜh, -∂ₛh))` on that ball. -/
theorem exists_embeddedDisk_smul_charField_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsEmbeddedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
  first
  | exact _root_.solution H hH e ρ r he hr hrρ W hW hW0 K hK hKr hdiv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
