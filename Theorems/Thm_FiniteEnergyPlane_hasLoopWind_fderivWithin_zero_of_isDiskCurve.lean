import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_isInXi_piXi_and_omega0_piXi
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_continuousAt_xiCoordC_prod
import Theorems.Thm_FiniteEnergyPlane_continuousAt_reeb
import Theorems.Thm_FiniteEnergyPlane_crEquations_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_fderivWithin_ccwLoop_mem_range_fderiv
import Theorems.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_isDiskCurve
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_xiCoordC_fderiv_charField
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_re_mul_add_im_mul
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_zpow
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_zero_of_forall_ne_ray
import Theorems.Thm_FiniteEnergyPlane_im_conj_xiCoordC_mul
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma l39_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

private lemma l39_xiCoordC_eq (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v =
      ((omega0 v (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))) : ℝ) : ℂ) +
        ((omega0 (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))) v : ℝ) : ℂ) *
          Complex.I := by
  rw [l39_omega0_eq, l39_omega0_eq]
  have hc : xiCoordC H x v =
      ⟨HryniewiczCriterion.omega0 v (HryniewiczCriterion.xiFrame2 H x),
        HryniewiczCriterion.omega0 (HryniewiczCriterion.xiFrame1 H x) v⟩ := rfl
  rw [hc]
  apply Complex.ext
  · simp; rfl
  · simp; rfl

private lemma l39_xiCoordC_add_smul (H : V 1 → ℝ) (x v v' : V 1) (a b : ℝ) :
    xiCoordC H x (a • v + b • v') = a * xiCoordC H x v + b * xiCoordC H x v' := by
  simp only [l39_xiCoordC_eq, l39_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

private lemma l39_xiCoordC_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) : xiCoordC H x (reeb H x) = 0 := by
  obtain ⟨h1, h2, -⟩ := (xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1).2.2 x (hH.2.2 x hx)
  have hR := (reeb_spec H hH x hx).2.2.2
  have e1 := hR _ h1.2
  have e2 := hR _ h2.2
  have e3 : ∀ a b : V 1, omega0 a b = - omega0 b a := by
    intro a b
    simp only [l39_omega0_eq, HryniewiczCriterion.omega0]; ring
  rw [l39_xiCoordC_eq, e2, e3, e1]; simp

private lemma l39_xiCoordC_piXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) (v : V 1) : xiCoordC H x (piXi H x v) = xiCoordC H x v := by
  have : piXi H x v = (1 : ℝ) • v + (-liouville x v) • reeb H x := by
    unfold piXi; module
  rw [this, l39_xiCoordC_add_smul, l39_xiCoordC_reeb H hH hx]; simp

private lemma l39_xiCoordC_zero (H : V 1 → ℝ) (x : V 1) : xiCoordC H x 0 = 0 := by
  have := l39_xiCoordC_add_smul H x 0 0 0 0
  simpa using this

/-- A tangent vector of `S` with zero `ξ`-coordinates is a multiple of the Reeb vector. -/
private lemma l39_piXi_eq_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x w : V 1}
    (hx : x ∈ energySurface H) (hw : fderiv ℝ H x w = 0) (h0 : xiCoordC H x w = 0) :
    piXi H x w = 0 := by
  have h1 := (isInXi_piXi_and_omega0_piXi H hH x hx w w hw hw).1
  rw [eq_xiCoordC_smul_xiFrame H hH hx h1, l39_xiCoordC_piXi H hH hx, h0]
  simp

private lemma l39_uniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)

private lemma l39_W_contDiffOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => proj H (u z)) (closedBall 0 1) := fun z hz =>
  (contDiffAt_aCoord_proj H hH _ (hu0 z hz)).2.comp_contDiffWithinAt z (hu z hz)

/-- Continuity of the coordinates of `Dw(z) v(z)` on the closed disk. -/
private lemma l39_coord_continuousOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (v : ℂ → ℂ) (hv : Continuous v) :
    ContinuousOn (fun z => xiCoordC H (proj H (u z))
      (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z (v z))) (closedBall 0 1) := by
  have hW := l39_W_contDiffOn H hH u hu hu0
  have hd := hW.continuousOn_fderivWithin l39_uniq (by simp)
  intro z hz
  have h1 : ContinuousWithinAt (fun z => (proj H (u z),
      fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z (v z))) (closedBall 0 1) z :=
    (hW.continuousOn z hz).prodMk ((hd z hz).clm_apply hv.continuousWithinAt)
  exact (continuousAt_xiCoordC_prod H hH (proj_mem_energySurface H hH _ (hu0 z hz))).comp_continuousWithinAt
    (f := fun z => (proj H (u z),
      fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z (v z))) h1

private lemma l39_fderivWithin_eq (f : ℂ → V 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderivWithin ℝ f (closedBall 0 1) z = fderiv ℝ f z :=
  fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma l39b_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

private lemma l39b_hasDerivAt_ccwLoop (t : ℝ) :
    HasDerivAt (ccwLoop 1) ((2 * π) • (Complex.I * ccwLoop 1 t)) t := by
  unfold ccwLoop
  have h1 : HasDerivAt (fun s : ℝ => ((2 * π * s : ℝ) : ℂ) * Complex.I) (((2 * π : ℝ) : ℂ) * Complex.I) t := by
    have h0 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact h0.ofReal_comp.mul_const Complex.I
  have h2 := h1.cexp.const_mul ((1 : ℝ) : ℂ)
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

private lemma l39b_continuous_ccwLoop : Continuous (ccwLoop 1) :=
  continuous_iff_continuousAt.2 fun t => (l39b_hasDerivAt_ccwLoop t).continuousAt

private lemma l39b_periodic_ccwLoop : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  unfold ccwLoop
  have : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I = ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma l39b_omega0_continuous : Continuous (fun p : V 1 × V 1 => omega0 p.1 p.2) := by
  have : (fun p : V 1 × V 1 => omega0 p.1 p.2) =
      fun p : V 1 × V 1 => HryniewiczCriterion.omega0 p.1 p.2 := by
    funext p; exact l39_omega0_eq _ _
  rw [this]; unfold HryniewiczCriterion.omega0; fun_prop

private lemma l39b_liouville_add_smul (x v w : V 1) (a b : ℝ) :
    liouville x (a • v + b • w) = a * liouville x v + b * liouville x w := by
  simp only [liouville, l39_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma l39b_piXi_add_smul (H : V 1 → ℝ) (x v w : V 1) (a b : ℝ) :
    piXi H x (a • v + b • w) = a • piXi H x v + b • piXi H x w := by
  unfold piXi; rw [l39b_liouville_add_smul]; module

/-- `dH ∘ Dw = 0` on the closed disk. -/
private lemma l39b_dH (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (W : ℂ → V 1)
    (hW : ContDiffOn ℝ ∞ W (closedBall 0 1)) (hWS : ∀ z ∈ closedBall (0 : ℂ) 1, H (W z) = 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (v : ℂ) :
    fderiv ℝ H (W z) (fderivWithin ℝ W (closedBall 0 1) z v) = 0 := by
  have h1 := ((hH.1.differentiable (by simp)) (W z)).hasFDerivAt.comp_hasFDerivWithinAt z
    ((hW.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (H ∘ W) (0 : ℂ →L[ℝ] ℝ) (closedBall 0 1) z :=
    (hasFDerivWithinAt_const (1 : ℝ) z _).congr (fun y hy => hWS y hy) (hWS z hz)
  have := congrArg (fun L => L v) ((l39_uniq z hz).eq h1 h2)
  simpa using this

/-- The Cauchy–Riemann equation for `π Dw` on the closed disk. -/
private lemma l39b_cr (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    piXi H (proj H (u z)) (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z 1) +
      J (proj H (u z)) (piXi H (proj H (u z))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z Complex.I)) = 0 := by
  have hW := l39_W_contDiffOn H hH u hu hu0
  have hd := hW.continuousOn_fderivWithin l39_uniq (by simp)
  have hpi : ∀ v : ℂ, ContinuousOn (fun z => piXi H (proj H (u z))
      (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z v)) (closedBall 0 1) := by
    intro v y hy
    have h1 := hW.continuousOn y hy
    have h2 := (hd y hy).clm_apply (continuousWithinAt_const (b := v))
    have h3 := (continuousAt_reeb H hH _ (proj_mem_energySurface H hH _ (hu0 y hy))).comp_continuousWithinAt
      (f := fun z => proj H (u z)) h1
    have h4 := (l39b_omega0_continuous.continuousAt).comp_continuousWithinAt
      (f := fun z => (proj H (u z), fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z v))
      (h1.prodMk h2)
    exact h2.sub ((h4.div_const 2).smul h3)
  have hc : ContinuousOn (fun z => piXi H (proj H (u z))
      (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z 1) +
      J (proj H (u z)) (piXi H (proj H (u z))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) z Complex.I))) (closedBall 0 1) :=
    (hpi 1).add ((hJ.1.continuous.comp_continuousOn hW.continuousOn).clm_apply (hpi Complex.I))
  refine Set.EqOn.of_subset_closure (s := ball 0 1) (g := fun _ => (0 : V 1)) ?_ hc continuousOn_const
    ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge hz
  intro y hy
  have hd' : DifferentiableAt ℝ u y := ((hu.mono ball_subset_closedBall).differentiableOn (by simp) y hy).differentiableAt
    (isOpen_ball.mem_nhds hy)
  have := (crEquations_aCoord_proj H hH J hJ u y hd' (hu0 y (ball_subset_closedBall hy)) (hhol y hy).2).2.2
  simp only [l39_fderivWithin_eq _ hy]
  exact this

private lemma l39b_liouville_charField (e : ℂ → V 1) (z : ℂ) :
    liouville (e z) (fderiv ℝ e z (charField e z)) = 0 := by
  have h : charField e z = (liouville (e z) (dt e z)) • (1 : ℂ) + (-liouville (e z) (ds e z)) • Complex.I := by
    apply Complex.ext <;> simp [charField]
  rw [h, map_add, map_smul, map_smul, l39b_liouville_add_smul]
  simp only [ds, dt]; ring

private theorem l39_bd (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (u : ℂ → V 1) (hu : IsDiskCurve H J e z₀ (ball 0 1) ∅ u)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 1) u c)
    (hR : ∀ t, reeb H (e (c t)) ∉ Set.range (fderiv ℝ e (c t))) :
    HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0 := by
  obtain ⟨-, hs, hu0, hhol, -, -⟩ := id hu
  simp only [Finset.coe_empty, Set.diff_empty] at hs hu0 hhol
  have hsub : ball (0 : ℂ) 1 ⊆ ball 0 ρ := ball_subset_ball he.2.1.le
  have hcb : ∀ t, c t ∈ ball (0 : ℂ) 1 := fun t => (hc.1 t).1
  have hcc : Continuous c := by
    have h1 : Continuous fun t => (c t - z₀) + z₀ := hc.2.1.add continuous_const
    simpa only [sub_add_cancel] using h1
  have hbd := fun t => (aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ he z₀ (ball 0 1) hsub ∅ u hu
    (by simp)).2.1 t
  set W : ℂ → V 1 := fun z => proj H (u z) with hWdef
  set D : Set ℂ := closedBall 0 1 with hD
  have hW : ContDiffOn ℝ ∞ W D := l39_W_contDiffOn H hH u hs hu0
  have hWS : ∀ z ∈ D, W z ∈ energySurface H := fun z hz => proj_mem_energySurface H hH _ (hu0 z hz)
  have hz : ∀ t, ccwLoop 1 t ∈ D := fun t => by simp [hD, l39b_norm_ccwLoop t]
  have heS : ∀ t, e (c t) ∈ energySurface H := fun t => he.2.2.1 (hsub (hcb t))
  have hWe : ∀ t, W (ccwLoop 1 t) = e (c t) := by
    intro t
    have := proj_smul_eq_of_mem_energySurface H hH _ (heS t) 1 one_pos
    rw [one_smul] at this
    simp only [hWdef, (hc.1 t).2, this]
  -- the derivatives of `u` and `w` along the circle agree
  have hdu : ∀ t, HasDerivAt (fun s => u (ccwLoop 1 s))
      ((2 * π) • fderivWithin ℝ u D (ccwLoop 1 t) (Complex.I * ccwLoop 1 t)) t := by
    intro t
    have := (hs.differentiableOn (by simp) _ (hz t)).hasFDerivWithinAt.comp_hasDerivAt t
      (l39b_hasDerivAt_ccwLoop t) (Eventually.of_forall hz)
    rwa [map_smul] at this
  have hdW : ∀ t, HasDerivAt (fun s => W (ccwLoop 1 s))
      ((2 * π) • fderivWithin ℝ W D (ccwLoop 1 t) (Complex.I * ccwLoop 1 t)) t := by
    intro t
    have := (hW.differentiableOn (by simp) _ (hz t)).hasFDerivWithinAt.comp_hasDerivAt t
      (l39b_hasDerivAt_ccwLoop t) (Eventually.of_forall hz)
    rwa [map_smul] at this
  have hWu : (fun s => W (ccwLoop 1 s)) = fun s => u (ccwLoop 1 s) := by
    funext s; rw [hWe s, (hc.1 s).2]
  have hpi : (2 * π) ≠ 0 := by positivity
  have hEq : ∀ t, fderivWithin ℝ W D (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) =
      fderivWithin ℝ u D (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) := by
    intro t
    have h1 := hdW t
    rw [hWu] at h1
    exact smul_right_injective _ hpi (h1.unique (hdu t))
  have hv : ∀ t, ∃ v : ℂ, fderiv ℝ e (c t) v = fderivWithin ℝ W D (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∧
      0 < liouville (e (c t)) (fderiv ℝ e (c t) v) := by
    intro t
    obtain ⟨v, hv⟩ := fderivWithin_ccwLoop_mem_range_fderiv e (he.1.of_le (by simp)) c hcc
      (fun t => he.2.2.2.2 _ (hsub (hcb t))) u (hs.of_le (by simp)) (fun t => (hc.1 t).2) t
    refine ⟨v, hv.trans (hEq t).symm, ?_⟩
    have h1 := hbd t
    rw [(hdu t).deriv, (hc.1 t).2, ← hv] at h1
    have h2 := l39b_liouville_add_smul (e (c t)) (fderiv ℝ e (c t) v) 0 (2 * π) 0
    simp only [smul_zero, add_zero, zero_mul] at h2
    rw [h2] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  have hdHe : ∀ t v, fderiv ℝ H (e (c t)) (fderiv ℝ e (c t) v) = 0 := by
    intro t v
    have h1 := ((hH.1.differentiable (by simp)) (e (c t))).hasFDerivAt.comp (c t)
      ((he.1.differentiable (by simp)) (c t)).hasFDerivAt
    have h2 : HasFDerivAt (H ∘ e) (0 : ℂ →L[ℝ] ℝ) (c t) :=
      (hasFDerivAt_const (1 : ℝ) (c t)).congr_of_eventuallyEq
        (mem_of_superset (isOpen_ball.mem_nhds (hsub (hcb t))) fun y hy => he.2.2.1 hy)
    have := congrArg (fun L => L v) (h1.unique h2)
    simpa using this
  -- the two coordinate loops
  set p : ℝ → ℂ := fun t => xiCoordC H (W (ccwLoop 1 t))
    (fderivWithin ℝ W D (ccwLoop 1 t) (Complex.I * ccwLoop 1 t)) with hp
  set q : ℝ → ℂ := fun t => xiCoordC H (W (ccwLoop 1 t))
    (fderivWithin ℝ W D (ccwLoop 1 t) (-ccwLoop 1 t)) with hq
  have hpc : Continuous p :=
    (l39_coord_continuousOn H hH u hs hu0 (fun z => Complex.I * z) (by fun_prop)).comp_continuous
      l39b_continuous_ccwLoop hz
  have hqc : Continuous q :=
    (l39_coord_continuousOn H hH u hs hu0 (fun z => -z) (by fun_prop)).comp_continuous
      l39b_continuous_ccwLoop hz
  have hpp : Function.Periodic p 1 := fun t => by simp only [hp, l39b_periodic_ccwLoop t]
  have hqp : Function.Periodic q 1 := fun t => by simp only [hq, l39b_periodic_ccwLoop t]
  have hV := hasLoopWind_xiCoordC_fderiv_charField H hH e ρ he z₀ hz₀ c hcb hc.2
  have hp1 : HasLoopWind p 1 := by
    set F : ℝ → ℝ → ℂ := fun l t => ((1 - l : ℝ) : ℂ) * xiCoordC H (e (c t)) (fderiv ℝ e (c t) (charField e (c t))) +
      (l : ℂ) * p t with hF
    have h := hasLoopWind_of_continuousOn_family (a := 0) (b := 1) F ?_ ?_ ?_ (k := 1) ?_ 1 (by simp)
    · simpa [hF] using h
    · refine Continuous.continuousOn ?_
      have h1 := hV.1.comp (continuous_snd (X := ℝ) (Y := ℝ))
      have h2 := hpc.comp (continuous_snd (X := ℝ) (Y := ℝ))
      have h3 : Continuous fun x : ℝ × ℝ => ((1 - x.1 : ℝ) : ℂ) := by fun_prop
      have h4 : Continuous fun x : ℝ × ℝ => ((x.1 : ℝ) : ℂ) := by fun_prop
      exact (h3.mul h1).add (h4.mul h2)
    · intro l _ t
      have := hV.2.1 t
      simp only [hF, hpp t] at this ⊢
      rw [this]
    · intro l hl t h0
      obtain ⟨v, hv1, hv2⟩ := hv t
      simp only [hF, hp] at h0
      rw [hWe t, ← hv1, ← l39_xiCoordC_add_smul, ← map_smul, ← map_smul, ← map_add] at h0
      have h1 := l39_piXi_eq_zero H hH (heS t) (hdHe t _) h0
      have h2 : liouville (e (c t)) (fderiv ℝ e (c t) ((1 - l) • charField e (c t) + l • v)) =
          l * liouville (e (c t)) (fderiv ℝ e (c t) v) := by
        rw [map_add, map_smul, map_smul, l39b_liouville_add_smul, l39b_liouville_charField]; ring
      unfold piXi at h1
      rw [h2, sub_eq_zero] at h1
      rcases hl.1.eq_or_lt with h | h
      · subst h
        have := hV.2.2.1 t
        apply this
        simp only [zero_mul, zero_smul, sub_zero, one_smul, add_zero] at h1
        simp only [h1, l39_xiCoordC_zero]
      · have h3 := mul_pos h hv2
        refine hR t ⟨(l * liouville (e (c t)) (fderiv ℝ e (c t) v))⁻¹ • ((1 - l) • charField e (c t) + l • v), ?_⟩
        rw [map_smul, h1, smul_smul, inv_mul_cancel₀ h3.ne', one_smul]
    · simpa [hF] using hV
  have hkw : HasLoopWind (fun t => -Complex.I * starRingEnd ℂ (ccwLoop 1 t)) (-1) := by
    have h1 : HasLoopWind (ccwLoop 1) 1 := by simpa using hasLoopWind_ccwLoop_zpow 1
    have h2 : HasLoopWind (fun _ : ℝ => -Complex.I) 0 := by
      refine hasLoopWind_zero_of_forall_ne_ray _ continuous_const (fun _ => rfl) Complex.I Complex.I_ne_zero ?_
      intro t s hs h
      have := congrArg Complex.im h
      simp at this
      linarith
    have := hasLoopWind_mul h2 (hasLoopWind_conj h1)
    simpa using this
  have hfin := hasLoopWind_re_mul_add_im_mul hkw hp1 hqc hqp ?_
  · convert hfin using 2 with t
    set z := ccwLoop 1 t with hzt
    have hn : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [l39b_norm_ccwLoop, Complex.normSq_apply] at this
      simpa using this
    rw [l39_xiCoordC_piXi H hH (hWS _ (hz t))]
    simp only [hp, hq]
    rw [← l39_xiCoordC_add_smul, ← map_smul, ← map_smul, ← map_add]
    congr 2
    apply Complex.ext
    · simp; linarith
    · simp; ring
    norm_num
  · intro t
    set z := ccwLoop 1 t with hzt
    have hzD := hz t
    have hx := hWS z hzD
    have hdH := fun v => l39b_dH H hH W hW hWS hzD v
    have hxi := fun v => (isInXi_piXi_and_omega0_piXi H hH (W z) hx _ _ (hdH v) (hdH v)).1
    have hcr := l39b_cr H hH J hJ u hs hu0 hhol hzD
    set a := piXi H (W z) (fderivWithin ℝ W D z 1) with ha
    set b := piXi H (W z) (fderivWithin ℝ W D z Complex.I) with hb
    have hab : a = -(J (W z) b) := eq_neg_of_add_eq_zero_left hcr
    have hJa : J (W z) a = b := by
      rw [hab, map_neg, (hJ.2 (W z) hx b b (hxi _) (hxi _)).2.1, neg_neg]
    have hJb : J (W z) b = -a := by rw [hab, neg_neg]
    have e1 : piXi H (W z) (fderivWithin ℝ W D z (Complex.I * z)) = (-z.im) • a + z.re • b := by
      have : Complex.I * z = (-z.im) • (1 : ℂ) + z.re • Complex.I := by apply Complex.ext <;> simp
      rw [this, map_add, map_smul, map_smul, l39b_piXi_add_smul]
    have e2 : piXi H (W z) (fderivWithin ℝ W D z (-z)) = (-z.re) • a + (-z.im) • b := by
      have : -z = (-z.re) • (1 : ℂ) + (-z.im) • Complex.I := by apply Complex.ext <;> simp
      rw [this, map_add, map_smul, map_smul, l39b_piXi_add_smul]
    have e3 : piXi H (W z) (fderivWithin ℝ W D z (-z)) =
        J (W z) (piXi H (W z) (fderivWithin ℝ W D z (Complex.I * z))) := by
      rw [e1, e2, map_add, map_smul, map_smul, hJa, hJb]; module
    have hne : piXi H (W z) (fderivWithin ℝ W D z (Complex.I * z)) ≠ 0 := by
      intro h0
      apply hp1.2.2.1 t
      simp only [hp]
      rw [← l39_xiCoordC_piXi H hH hx, h0, l39_xiCoordC_zero]
    simp only [hp, hq]
    rw [← l39_xiCoordC_piXi H hH hx, ← l39_xiCoordC_piXi H hH hx (fderivWithin ℝ W D z (-z)),
      im_conj_xiCoordC_mul H hH hx (hxi (Complex.I * z)) (hxi (-z)), e3]
    exact (hJ.2 (W z) hx _ _ (hxi (Complex.I * z)) (hxi (Complex.I * z))).2.2.1 hne

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (u : ℂ → V 1) (hu : IsDiskCurve H J e z₀ (ball 0 1) ∅ u)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 1) u c)
    (hR : ∀ t, reeb H (e (c t)) ∉ Set.range (fderiv ℝ e (c t))) :
    HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0 :=
  l39_bd H hH J hJ e ρ he z₀ hz₀ u hu c hc hR

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `e` be an embedded disk in `S` whose characteristic field has the nicely elliptic point `z₀` as its only
zero, and let `u` be a `J̃`-holomorphic disk without punctures whose boundary loop is `t ↦ e(c(t))`, with `c` in the
open unit disk winding once around `z₀`. If the Reeb field is not tangent to `e` at the points `c(t)`, then the loop
`t ↦ π ∂ₛw(e^{2πit})`, `w = proj ∘ u` (derivative within the closed disk, coordinates in the global frame of `ξ`), is
nowhere zero and has winding number `0`. -/
theorem hasLoopWind_fderivWithin_zero_of_isDiskCurve (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (u : ℂ → V 1) (hu : IsDiskCurve H J e z₀ (ball 0 1) ∅ u)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 1) u c)
    (hR : ∀ t, reeb H (e (c t)) ∉ Set.range (fderiv ℝ e (c t))) :
    HasLoopWind (fun t => xiCoordC H (proj H (u (ccwLoop 1 t)))
      (piXi H (proj H (u (ccwLoop 1 t)))
        (fderivWithin ℝ (fun z => proj H (u z)) (closedBall 0 1) (ccwLoop 1 t) 1))) 0 := by
  first
  | exact _root_.solution H hH J hJ e ρ he z₀ hz₀ u hu c hc hR
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
