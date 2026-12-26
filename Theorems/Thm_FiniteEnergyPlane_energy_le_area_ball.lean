import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_energy_le_loopAction_of_aCoord_eq_zero
import Theorems.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_isDiskCurve
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_of_apply_eq_of_injective_fderiv
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_zero_of_forall_ne_ray
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_sub_zero_or_one_of_injOn
import Theorems.Thm_FiniteEnergyPlane_integral_wedge_deriv_eq_integral_hasLoopWind_mul

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace FiniteEnergyPlane

private theorem heg_scale {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V n) (hx : H x = 1) : scaleToS H x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 x hx0
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨r, hr0, hr1⟩
  unfold scaleToS
  rw [dif_pos e1, hru _ (Classical.choose_spec e1), hru 1 ⟨one_pos, by rw [one_smul]; exact hx⟩]

private theorem heg_ccwLoop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((this.mul contDiff_const).cexp)

private theorem heg_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop]
  rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

private theorem heg_exists_ccwLoop {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, ccwLoop 1 t = ζ := by
  refine ⟨Complex.arg ζ / (2 * π), ?_⟩
  have hn : ‖ζ‖ = 1 := by simpa using hζ
  unfold ccwLoop
  have : ((2 * π * (Complex.arg ζ / (2 * π)) : ℝ) : ℂ) = (Complex.arg ζ : ℂ) := by
    congr 1; field_simp
  rw [this]
  have := Complex.norm_mul_exp_arg_mul_I ζ
  rw [hn] at this
  push_cast at this ⊢
  simpa using this

private theorem heg_ccwLoop_injOn : Set.InjOn (ccwLoop 1) (Set.Ico 0 1) := by
  intro s hs t ht h
  simp only [ccwLoop, Complex.ofReal_one, one_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 := congrArg Complex.im hn
  simp at h1
  have h2 : s = t + n := by
    have hp := Real.two_pi_pos.ne'
    apply mul_left_cancel₀ hp
    linear_combination h1
  have h3 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h4 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have : n = 0 := by omega
  rw [h2, this]; simp

private theorem heg_liou_add (x v w : V 1) : liouville x (v + w) = liouville x v + liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

private theorem heg_liou_smul (x v : V 1) (a : ℝ) : liouville x (a • v) = a * liouville x v := by
  simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem heg_liou_eq (e : ℂ → V 1) (z w : ℂ) :
    liouville (e z) (fderiv ℝ e z w) = (charField e z).re * w.im - (charField e z).im * w.re := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, heg_liou_add, heg_liou_smul, heg_liou_smul]
  simp only [charField, ds, dt]
  ring

private theorem heg_liou_contDiff (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (w : ℂ) :
    ContDiff ℝ ∞ (fun z => liouville (e z) (fderiv ℝ e z w)) := by
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ e z w) :=
    (he.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  unfold liouville omega0 dot
  refine ContDiff.div_const (ContDiff.sum fun k _ => ContDiff.mul ?_ ((contDiff_apply ℝ ℝ k).comp hd)) _
  unfold j0
  split_ifs
  · exact ((contDiff_apply ℝ ℝ _).comp he).neg
  · exact (contDiff_apply ℝ ℝ _).comp he

private theorem heg_charField_contDiff (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (charField e) := by
  have h : charField e = fun z => ((liouville (e z) (fderiv ℝ e z Complex.I) : ℝ) : ℂ) +
      ((-liouville (e z) (fderiv ℝ e z 1) : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [charField, ds, dt]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (heg_liou_contDiff e he _)).add
    ((Complex.ofRealCLM.contDiff.comp (heg_liou_contDiff e he _).neg).mul contDiff_const)

private theorem heg_outside {c : ℝ → ℂ} (hc : Continuous c) (hper : Function.Periodic c 1) {R : ℝ}
    (hR : ∀ t, c t ∈ closedBall (0 : ℂ) R) {y : ℂ} (hy : y ∉ closedBall (0 : ℂ) R) :
    HasLoopWind (fun t => c t - y) 0 := by
  have hy' : R < ‖y‖ := by simpa using hy
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (by simpa using hR 0)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hR0.trans_lt hy')
  refine hasLoopWind_zero_of_forall_ne_ray _ (hc.sub continuous_const)
    (fun t => by simp only [hper t]) y hy0 fun t s hs h => ?_
  have h1 : c t = ((1 + s : ℝ) : ℂ) * y := by push_cast; linear_combination h
  have h2 : ‖c t‖ ≤ R := by simpa using hR t
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
  nlinarith [norm_nonneg y]

private theorem heg_range_null {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) : volume (Set.range c) = 0 := by
  have h1 : Set.range c = (fun z : ℂ => c z.re) '' Set.univ := by
    ext y; constructor
    · rintro ⟨t, rfl⟩; exact ⟨(t : ℂ), trivial, by simp⟩
    · rintro ⟨z, -, rfl⟩; exact ⟨z.re, rfl⟩
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℝ (deriv c z.re)).comp Complex.reCLM) ?_ ?_
  · intro z _
    have := ((hc.differentiable one_ne_zero z.re).hasDerivAt.hasFDerivAt.comp z
      Complex.reCLM.hasFDerivAt)
    exact this.hasFDerivWithinAt
  · intro z _
    by_contra hdet
    have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
    have h2 : (LinearMap.equivOfDetNeZero _ hdet) Complex.I = (LinearMap.equivOfDetNeZero _ hdet) 0 := by
      simp [LinearMap.equivOfDetNeZero]
    exact Complex.I_ne_zero (hinj h2)

private theorem heg_ofReal_integral_le (g : ℂ → ℝ) :
    ENNReal.ofReal (∫ z, g z) ≤ ∫⁻ z, ENNReal.ofReal (g z) := by
  by_cases hg : Integrable g
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    exact ENNReal.ofReal_toReal_le
  · rw [integral_undef hg]; simp

/-- The planar inequality. -/
private theorem heg_planar (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (r : ℝ) (z₀ : ℂ) (c : ℝ → ℂ)
    (hc : ContDiff ℝ 2 c) (hcA : ∀ t, c t ∈ closedBall (0 : ℂ) r) (hinj : Set.InjOn c (Set.Ico 0 1))
    (h0 : ∀ t, deriv c t ≠ 0) (hw : HasLoopWind (fun t => c t - z₀) 1) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..1, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))) ≤
      ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) := by
  have hper : Function.Periodic c 1 := fun t => sub_left_injective (hw.2.1 t)
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  let χ : ContDiffBump (0 : ℂ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  set X : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) * charField e z with hXdef
  have hX : ContDiff ℝ ∞ X :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (heg_charField_contDiff e he)
  have hXK : HasCompactSupport X := by
    have : HasCompactSupport (fun z => ((χ z : ℝ) : ℂ)) :=
      χ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    exact this.mul_right
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 (|r| + 1) :=
    closedBall_subset_ball (by linarith [le_abs_self r])
  have hXV : ∀ z ∈ ball (0 : ℂ) (|r| + 1), X z = charField e z := by
    intro z hz
    have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [hXdef, this]
  have hXev : ∀ z ∈ closedBall (0 : ℂ) r, X =ᶠ[𝓝 z] charField e := fun z hz =>
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsub hz)) hXV
  have hW : ∀ z, ∃ k : ℤ, (∀ t, c t ≠ z) → HasLoopWind (fun t => c t - z) k := by
    intro z
    by_cases h : ∀ t, c t ≠ z
    · obtain ⟨k, hk⟩ := exists_hasLoopWind (fun t => c t - z) (hc.continuous.sub continuous_const)
        (fun t => by simp only [hper t]) (fun t => sub_ne_zero.2 (h t))
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose W hW using hW
  have hG := integral_wedge_deriv_eq_integral_hasLoopWind_mul X (hX.of_le (by exact_mod_cast le_top))
    hXK c hc1 W hW
  have hL : (∫ t in (0 : ℝ)..1, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))) =
      ∫ t in (0 : ℝ)..1, ((X (c t)).re * (deriv c t).im - (X (c t)).im * (deriv c t).re) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [heg_liou_eq, hXV _ (hsub (hcA t))]
  rw [hL, hG]
  refine (heg_ofReal_integral_le _).trans ?_
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono_ae ?_
  have n1 : ∀ᵐ z : ℂ, z ∉ Set.range c := measure_eq_zero_iff_ae_notMem.1 (heg_range_null hc1)
  have n2 : ∀ᵐ z : ℂ, z ∉ sphere (0 : ℂ) r :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 r)
  filter_upwards [n1, n2] with z hz1 hz2
  have hoff : ∀ t, c t ≠ z := fun t ht => hz1 ⟨t, ht⟩
  rcases hasLoopWind_sub_zero_or_one_of_injOn c hc hper hinj h0 z₀ hw z hoff with h | h
  · rw [hasLoopWind_unique (hW z hoff) h]; simp
  · have hzc : z ∈ closedBall (0 : ℂ) r := by
      by_contra hn
      exact absurd (hasLoopWind_unique h (heg_outside hc.continuous hper hcA hn)) one_ne_zero
    have hzb : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball]
      exact lt_of_le_of_ne (mem_closedBall.1 hzc) fun h => hz2 (mem_sphere.2 h)
    rw [hasLoopWind_unique (hW z hoff) h, Set.indicator_of_mem hzb, (hXev z hzc).fderiv_eq,
      charField_div_eq_omega0 e he z]
    simp

private theorem energy_le_area_ball_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hrρ : r < ρ) (z₀ : ℂ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (closedBall 0 r) u) :
    energy H (ball 0 1) u ≤ ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) := by
  obtain ⟨hdc, hui, -⟩ := id hu
  obtain ⟨hesm, hρ, hmaps, -, hfinj⟩ := id he
  obtain ⟨hΓ₁, hsm, hu0, hhol, -, c, hcbd, hw⟩ := id hdc
  have hAρ : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hcρ : ∀ t, c t ∈ ball (0 : ℂ) ρ := fun t => hAρ (hcbd t).1
  have hS : ∀ t, H (e (c t)) = 1 := fun t => hmaps (hcρ t)
  have hpos := (aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ he z₀
    (closedBall 0 r) hAρ ∅ u hdc (by simp)).2.1
  have hbd : ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (u z) = 0 := by
    intro z hz
    obtain ⟨t, rfl⟩ := heg_exists_ccwLoop hz
    rw [(hcbd t).2, aCoord, heg_scale H hH _ (hS t)]; simp
  have hE := energy_le_loopAction_of_aCoord_eq_zero H hH J hJ ∅ hΓ₁ u hsm hu0 hhol hbd (by simp)
  have hdiff : ball (0 : ℂ) 1 \ ((∅ : Finset ℂ) : Set ℂ) = ball 0 1 := by simp
  rw [hdiff] at hE
  refine hE.trans ?_
  -- the boundary loop
  set w : ℝ → V 1 := fun t => u (ccwLoop 1 t) with hwdef
  have hwsm : ContDiff ℝ ∞ w :=
    hsm.comp_contDiff heg_ccwLoop_contDiff fun t => ⟨by simp [heg_norm_ccwLoop], by simp⟩
  have hcont : Continuous c := by
    have : Continuous fun t => (c t - z₀) + z₀ := hw.1.add continuous_const
    simpa using this
  have hweq : w = fun t => e (c t) := funext fun t => (hcbd t).2
  have hc2 : ContDiff ℝ 2 c := by
    have := contDiffOn_of_apply_eq_of_injective_fderiv (E := V 1) (l := 2) (by norm_num) isOpen_univ
      (F := fun p : ℝ × ℂ => e p.2) (g := w) (ρ := c)
      ((contDiff_infty.1 hesm 2).comp contDiff_snd).contDiffOn
      (contDiff_infty.1 hwsm 2).contDiffOn hcont.continuousOn
      (fun t _ => (hcbd t).2.symm) (fun t _ => hfinj _ (hcρ t))
    exact contDiffOn_univ.1 this
  have hderiv : ∀ t, deriv w t = fderiv ℝ e (c t) (deriv c t) := by
    intro t
    rw [hweq]
    have h1 : HasDerivAt c (deriv c t) t := ((hc2.differentiable two_ne_zero) t).hasDerivAt
    have h2 : HasFDerivAt e (fderiv ℝ e (c t)) (c t) :=
      ((hesm.differentiable (by simp)) (c t)).hasFDerivAt
    exact (h2.comp_hasDerivAt t h1).deriv
  have hloop : loopInS H u (ccwLoop 1) = w := by
    funext t
    simp only [loopInS, hwdef]
    rw [(hcbd t).2, proj, heg_scale H hH _ (hS t), one_smul]
  have hact : loopAction H u (ccwLoop 1) =
      ∫ t in (0 : ℝ)..1, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) := by
    unfold loopAction
    rw [hloop]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hderiv t]
    rw [hweq]
  have h0 : ∀ t, deriv c t ≠ 0 := by
    intro t h
    have h1 : 0 < liouville (u (ccwLoop 1 t)) (deriv w t) := hpos t
    rw [hderiv t, h, map_zero] at h1
    simp [liouville, omega0, dot] at h1
  have hinj : Set.InjOn c (Set.Ico 0 1) := by
    intro s hs t ht hst
    refine heg_ccwLoop_injOn hs ht (hui ?_ ?_ ?_)
    · simp [heg_norm_ccwLoop]
    · simp [heg_norm_ccwLoop]
    · rw [(hcbd s).2, (hcbd t).2, hst]
  rw [hact]
  exact heg_planar e hesm r z₀ c hc2 (fun t => (hcbd t).1) hinj h0 hw

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hrρ : r < ρ) (z₀ : ℂ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (closedBall 0 r) u) :
    energy H (ball 0 1) u ≤ ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) :=
  energy_le_area_ball_aux H hH J hJ e ρ he r hrρ z₀ u hu

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Lemma 33 (the energy bound). Let `e` embed the disk of radius `ρ` into `S`, and let `r < ρ`. An
embedded `J̃`-holomorphic disk with boundary loop in `e({|z| ≤ r})` has Hofer energy at most the positive
part of the `dλ₀`-area of `e` on the disk of radius `r`. -/
theorem energy_le_area_ball (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hrρ : r < ρ) (z₀ : ℂ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (closedBall 0 r) u) :
    energy H (ball 0 1) u ≤ ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) := by
  first
  | exact _root_.solution H hH J hJ e ρ he r hrρ z₀ u hu
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
