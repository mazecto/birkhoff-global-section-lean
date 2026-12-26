import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting
import Theorems.Thm_FiniteEnergyPlane_disk_dbar_exists_interpolating_pow
import Theorems.Thm_FiniteEnergyPlane_disk_riemannHilbert_eLpNorm_le
import Theorems.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate_zpow_zeroOrder
import Theorems.Thm_FiniteEnergyPlane_exists_contDiffOn_compl_eqOn_closedBall_diff

section




/-! # `∂̄` on the closed disk with real boundary values: `W^{1,p}` and `W^{2,p}` estimates -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

noncomputable section

namespace PDK

private theorem hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => (Complex.norm_mul_exp_arg_mul_I c).symm, ?_⟩
  simp

private theorem hasDerivAt_ccwLoop_one (t : ℝ) :
    HasDerivAt (ccwLoop 1) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) t := by
  have h : HasDerivAt (fun s : ℝ => ((2 * π * s : ℝ) : ℂ) * Complex.I)
      (((2 * π : ℝ) : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact h1.ofReal_comp.mul_const _
  have := h.cexp.const_mul ((1 : ℝ) : ℂ)
  refine this.congr_deriv ?_
  simp only [ccwLoop, Complex.real_smul]
  ring

private lemma norm_ccw (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop, norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

/-- The space of `ℝ`-bilinear maps. -/
private abbrev BL := ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)

private lemma apply_eq (T : ℂ →L[ℝ] ℂ) (c : ℂ) : T c = c.re • T 1 + c.im • T Complex.I := by
  conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by
    simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im c).symm]
  rw [map_add, map_smul, map_smul]

/-- Pointwise algebra: a symmetric bilinear `H` is controlled by `H(·, V)` and `H(·,1) + i H(·,i)`. -/
private lemma norm_hess_le (H : BL) (hs : ∀ a b, H a b = H b a) (V : ℂ) (a d : ℝ)
    (ha : ∀ ξ, ‖H ξ V‖ ≤ a * ‖ξ‖) (hd : ∀ ξ, ‖H ξ 1 + Complex.I * H ξ Complex.I‖ ≤ d * ‖ξ‖) :
    ‖V‖ * ‖H‖ ≤ 4 * a + 12 * (‖V‖ * d) := by
  have hV := norm_nonneg V
  have ha1 := ha 1
  have hd1 := hd 1
  have hdI := hd Complex.I
  rw [norm_one, mul_one] at ha1 hd1
  rw [Complex.norm_I, mul_one] at hdI
  rw [hs Complex.I 1] at hdI
  set X := H 1 1
  set Y := H 1 Complex.I
  set Z := H Complex.I Complex.I
  have hV1 : H 1 V = V.re • X + V.im • Y := apply_eq _ _
  have hre := Complex.abs_re_le_norm V
  have hY : ‖V‖ * ‖Y‖ ≤ a + ‖V‖ * d := by
    have e : (V * (-Complex.I)) * Y = H 1 V - V.re • (X + Complex.I * Y) := by
      rw [hV1]
      apply Complex.ext <;> simp <;> ring
    have : ‖V‖ * ‖Y‖ = ‖(V * (-Complex.I)) * Y‖ := by simp
    rw [this, e]
    refine (norm_sub_le _ _).trans (add_le_add ha1 ?_)
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have hX : ‖V‖ * ‖X‖ ≤ a + 2 * (‖V‖ * d) := by
    have : ‖X‖ ≤ d + ‖Y‖ := by
      have e : X = (X + Complex.I * Y) - Complex.I * Y := by ring
      calc ‖X‖ = ‖(X + Complex.I * Y) - Complex.I * Y‖ := by rw [← e]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hd1 (by simp))
    nlinarith
  have hZ : ‖V‖ * ‖Z‖ ≤ a + 2 * (‖V‖ * d) := by
    have : ‖Z‖ ≤ d + ‖Y‖ := by
      have e : Complex.I * Z = (Y + Complex.I * Z) - Y := by ring
      calc ‖Z‖ = ‖Complex.I * Z‖ := by simp
        _ = ‖(Y + Complex.I * Z) - Y‖ := by rw [← e]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hdI le_rfl)
    nlinarith
  have hH : ‖H‖ ≤ ‖X‖ + 2 * ‖Y‖ + ‖Z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
    have e : H ξ η = (ξ.re * η.re) • X + (ξ.re * η.im + ξ.im * η.re) • Y + (ξ.im * η.im) • Z := by
      rw [apply_eq (H ξ) η, hs ξ 1, hs ξ Complex.I, apply_eq (H 1) ξ, apply_eq (H Complex.I) ξ,
        hs Complex.I 1]
      simp only [smul_add, smul_smul]
      show _ = _ • X + _ • Y + _ • Z
      module
    have r1 := Complex.abs_re_le_norm ξ
    have r2 := Complex.abs_im_le_norm ξ
    have r3 := Complex.abs_re_le_norm η
    have r4 := Complex.abs_im_le_norm η
    have p1 : |ξ.re * η.re| ≤ ‖ξ‖ * ‖η‖ := by rw [abs_mul]; gcongr
    have p2 : |ξ.re * η.im + ξ.im * η.re| ≤ 2 * (‖ξ‖ * ‖η‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have : |ξ.re| * |η.im| ≤ ‖ξ‖ * ‖η‖ := by gcongr
      have : |ξ.im| * |η.re| ≤ ‖ξ‖ * ‖η‖ := by gcongr
      linarith
    have p3 : |ξ.im * η.im| ≤ ‖ξ‖ * ‖η‖ := by rw [abs_mul]; gcongr
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ (‖ξ‖ * ‖η‖) * ‖X‖ + (2 * (‖ξ‖ * ‖η‖)) * ‖Y‖ + (‖ξ‖ * ‖η‖) * ‖Z‖ := by gcongr
      _ = _ := by ring
  have hd0 : 0 ≤ ‖V‖ * d := mul_nonneg hV ((norm_nonneg _).trans hd1)
  calc ‖V‖ * ‖H‖ ≤ ‖V‖ * (‖X‖ + 2 * ‖Y‖ + ‖Z‖) := by gcongr
    _ = ‖V‖ * ‖X‖ + 2 * (‖V‖ * ‖Y‖) + ‖V‖ * ‖Z‖ := by ring
    _ ≤ _ := by linarith

/-- Derivative of `z ↦ Dv(z)(V z)`. -/
private lemma fderiv_field {v V : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) {V' : ℂ} {z : ℂ} (hV : HasDerivAt V V' z)
    (ξ : ℂ) : fderiv ℝ (fun y => fderiv ℝ v y (V y)) z ξ =
      fderiv ℝ (fderiv ℝ v) z ξ (V z) + fderiv ℝ v z (V' * ξ) := by
  have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z :=
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt V ((ContinuousLinearMap.toSpanSingleton ℂ V').restrictScalars ℝ) z :=
    hV.hasFDerivAt.restrictScalars ℝ
  rw [(h1.clm_apply h2).fderiv]
  simp [add_comm, mul_comm]

private lemma symm_hess {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (z a b : ℂ) :
    fderiv ℝ (fderiv ℝ v) z a b = fderiv ℝ (fderiv ℝ v) z b a :=
  (hv.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq a b

/-- `D(∂̄v)` in terms of the second derivative. -/
private lemma fderiv_dbar {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (z ξ : ℂ) :
    fderiv ℝ (DbarRegularity.dbar v) z ξ =
      fderiv ℝ (fderiv ℝ v) z ξ 1 + Complex.I * fderiv ℝ (fderiv ℝ v) z ξ Complex.I := by
  have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z :=
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have e1 := h1.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have e2 := (h1.clm_apply (hasFDerivAt_const Complex.I z)).const_smul Complex.I
  have : HasFDerivAt (DbarRegularity.dbar v) _ z := e1.add e2
  rw [this.fderiv]
  simp

/-- `∂̄(Dv(V)) = D(∂̄v)(V) + conj(V') ∂̄v` for holomorphic `V`. -/
private lemma dbar_field {v V : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) {V' : ℂ} {z : ℂ} (hV : HasDerivAt V V' z) :
    DbarRegularity.dbar (fun y => fderiv ℝ v y (V y)) z =
      fderiv ℝ (DbarRegularity.dbar v) z (V z) + starRingEnd ℂ V' * DbarRegularity.dbar v z := by
  rw [fderiv_dbar hv]
  unfold DbarRegularity.dbar
  rw [fderiv_field hv hV, fderiv_field hv hV, symm_hess hv z 1, symm_hess hv z Complex.I,
    apply_eq (fderiv ℝ v z) (V' * 1), apply_eq (fderiv ℝ v z) (V' * Complex.I)]
  set p := fderiv ℝ v z 1
  set q := fderiv ℝ v z Complex.I
  simp only [smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

end PDK

open PDK in
/-- First order estimate for real boundary values, with the zeroth-order term on the right. -/
private theorem PDK_first (p : ℝ) (hp : 2 < p) : ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u →
    (∀ t : ℝ, (u (ccwLoop 1 t)).im = 0) →
    eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      C * (eLpNorm (DbarRegularity.dbar u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  obtain ⟨C, hC⟩ := disk_riemannHilbert_estimate_zpow_zeroOrder (fun _ => 0) continuousOn_const 0 p
    (by linarith)
  refine ⟨C, fun u hu hb => ?_⟩
  have h := hC u (hu.of_le (by exact_mod_cast le_top)).contDiffOn (fun t => ⟨(u (ccwLoop 1 t)).re, by
    rw [zpow_zero]; apply Complex.ext <;> simp [hb t]⟩) (fun _ => 0) aestronglyMeasurable_const
  have e : (fun z => ds u z + Complex.I * dt u z + (0 : ℂ →L[ℝ] ℂ) (u z) - 0) =
      DbarRegularity.dbar u := by
    ext1 z; simp [ds, dt, DbarRegularity.dbar]
  rw [e] at h
  simpa using h

open PDK in
/-- The field `u = Dv(V)` for a holomorphic `V`, tangent to the circle, with `‖V‖, ‖V'‖ ≤ 2`. -/
private theorem PDK_field (p : ℝ) (hp : 2 < p) : ∃ C : ℝ≥0, ∀ f v : ℂ → ℂ, ContDiff ℝ ∞ f →
    ContDiff ℝ ∞ v → (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) →
    (∀ z ∈ ball (0 : ℂ) 1, DbarRegularity.dbar v z = f z) →
    ∀ V V' : ℂ → ℂ, ContDiff ℝ ∞ V → (∀ z, HasDerivAt V (V' z) z) →
    (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ ≤ 2) → (∀ z ∈ ball (0 : ℂ) 1, ‖V' z‖ ≤ 2) →
    (∀ z : ℂ, ‖z‖ = 1 → ∃ r : ℝ, V z = r • (Complex.I * z)) →
    eLpNorm (fderiv ℝ fun z => fderiv ℝ v z (V z)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
      C * (eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  obtain ⟨C, hC⟩ := PDK_first p hp
  refine ⟨2 * C, fun f v hf hv hb hd V V' hVs hV hV2 hV2' hT => ?_⟩
  set q := ENNReal.ofReal p with hq
  set μ := (volume : Measure ℂ).restrict (ball 0 1) with hμ
  have hq1 : 1 ≤ q := by rw [hq]; exact ENNReal.one_le_ofReal.2 (by linarith)
  have hDv : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hus : ContDiff ℝ ∞ fun z => fderiv ℝ v z (V z) := hDv.clm_apply hVs
  have hur : ∀ t : ℝ, (fderiv ℝ v (ccwLoop 1 t) (V (ccwLoop 1 t))).im = 0 := by
    intro t
    obtain ⟨r, hr⟩ := hT _ (norm_ccw t)
    have h1 : HasDerivAt (fun s => v (ccwLoop 1 s))
        (fderiv ℝ v (ccwLoop 1 t) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t))) t :=
      ((hv.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_ccwLoop_one t)
    have h2 : HasDerivAt (fun s => (v (ccwLoop 1 s)).im)
        (fderiv ℝ v (ccwLoop 1 t) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t))).im t :=
      (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t h1
    have h3 : (fun s => (v (ccwLoop 1 s)).im) = fun _ => 0 := funext hb
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const t (0 : ℝ))
    rw [map_smul, Complex.smul_im, smul_eq_mul] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    rw [hr, map_smul, Complex.smul_im, h5, smul_zero]
  refine (hC _ hus hur).trans ?_
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have e1 : eLpNorm (DbarRegularity.dbar fun z => fderiv ℝ v z (V z)) q μ ≤
      2 * (eLpNorm (fderiv ℝ f) q μ + eLpNorm f q μ) := by
    have h : eLpNorm (DbarRegularity.dbar fun z => fderiv ℝ v z (V z)) q μ ≤
        eLpNorm ((2 : ℝ) • fun z => ‖fderiv ℝ f z‖ + ‖f z‖) q μ := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hae] with z hz
      rw [dbar_field hv (hV z), hd z hz]
      have : DbarRegularity.dbar v =ᶠ[𝓝 z] f := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hd y hy
      rw [this.fderiv_eq, Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      refine (norm_add_le _ _).trans ?_
      rw [mul_add]
      refine add_le_add ?_ ?_
      · rw [mul_comm]
        exact (fderiv ℝ f z).le_opNorm_of_le (hV2 z hz)
      · rw [norm_mul, RCLike.norm_conj]
        gcongr
        exact hV2' z hz
    refine h.trans ?_
    rw [eLpNorm_const_smul]
    have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
      rw [← ofReal_norm, Real.norm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2]
    gcongr
    refine (eLpNorm_add_le (hf.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      hf.continuous.norm.aestronglyMeasurable hq1).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
  have e2 : eLpNorm (fun z => fderiv ℝ v z (V z)) q μ ≤ 2 * eLpNorm (fderiv ℝ v) q μ := by
    have h : eLpNorm (fun z => fderiv ℝ v z (V z)) q μ ≤
        eLpNorm ((2 : ℝ) • fderiv ℝ v) q μ := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hae] with z hz
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg zero_le_two, mul_comm]
      exact (fderiv ℝ v z).le_opNorm_of_le (hV2 z hz)
    refine h.trans (le_of_eq ?_)
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
  refine (mul_le_mul' le_rfl (add_le_add e1 e2)).trans (le_of_eq ?_)
  push_cast; ring

open PDK in
private theorem disk_dbar_exists_real_boundary_estimate_aux (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧
      (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, DbarRegularity.dbar v z = f z) ∧
      eLpNorm v (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (iteratedFDeriv ℝ 2 v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  obtain ⟨C₀, hC₀⟩ := disk_riemannHilbert_eLpNorm_le (fun _ => 0) contDiffOn_const (fun _ => 1)
    contDiff_const 0 (hasLoopWind_const 1 one_ne_zero) Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0) p hp
  obtain ⟨C₁, hC₁⟩ := PDK_first p hp
  obtain ⟨C₂, hC₂⟩ := PDK_field p hp
  set q := ENNReal.ofReal p with hq
  set μ := (volume : Measure ℂ).restrict (ball 0 1) with hμ
  have hq1 : 1 ≤ q := by rw [hq]; exact ENNReal.one_le_ofReal.2 (by linarith)
  let c₁ : ℝ≥0 := C₁ * (1 + C₀)
  let c₂ : ℝ≥0 := 16 * (C₂ * (1 + c₁)) + 32 * c₁ + 48
  refine ⟨C₀ + c₁ + c₂, fun f hf => ?_⟩
  obtain ⟨w, hw, hwd, hwb, -, hw1⟩ := disk_dbar_exists_interpolating_pow 0 f hf.contDiffOn Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) Fin.elim0 0
  obtain ⟨v, hv', hvw⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff ∅ (by simp) w (by simpa using hw)
  have hv : ContDiff ℝ ∞ v := by simpa [contDiffOn_univ] using hv'
  have hvw' : EqOn v w (closedBall 0 1) := by simpa using hvw
  have hb : ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0 := fun t => by
    have hm : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by simp [norm_ccw]
    rw [hvw' (sphere_subset_closedBall hm)]
    obtain ⟨s, hs⟩ := hwb _ hm
    rw [hs]; simp
  have hv1 : v (ccwLoop 1 0) = 0 := by
    have : ccwLoop 1 0 = 1 := by simp [ccwLoop]
    rw [this, hvw' (by simp), hw1]; simp
  have hd : ∀ z ∈ ball (0 : ℂ) 1, DbarRegularity.dbar v z = f z := fun z hz => by
    have : v =ᶠ[𝓝 z] w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hvw' (ball_subset_closedBall hy)
    rw [← hwd z hz]
    simp [DbarRegularity.dbar, ds, dt, this.fderiv_eq]
  have hDv : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hdc : Continuous (DbarRegularity.dbar v) := by
    unfold DbarRegularity.dbar
    exact (hDv.continuous.clm_apply continuous_const).add
      ((hDv.continuous.clm_apply continuous_const).const_smul Complex.I)
  have hdcl : ∀ z ∈ closedBall (0 : ℂ) 1, DbarRegularity.dbar v z = f z := by
    have hcl : IsClosed {z | DbarRegularity.dbar v z = f z} := isClosed_eq hdc hf.continuous
    have h := hcl.closure_subset_iff.2 (fun z hz => hd z hz : ball (0 : ℂ) 1 ⊆ _)
    rw [closure_ball _ one_ne_zero] at h
    exact fun z hz => h hz
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  set N := eLpNorm f q μ with hN
  set N' := eLpNorm (fderiv ℝ f) q μ with hN'
  have hdN : eLpNorm (DbarRegularity.dbar v) q μ = N :=
    eLpNorm_congr_ae (hae.mono fun z hz => hd z hz)
  have h0 : eLpNorm v q μ ≤ C₀ * N := by
    have h := hC₀ 0 (by simp) v hv.contDiffOn fun t => ⟨(v (ccwLoop 1 t)).re, by
      apply Complex.ext <;> simp [hb t]⟩
    have e : (fun ζ => ds v ζ + Complex.I * dt v ζ + (0 : ℝ) • (0 : ℂ →L[ℝ] ℂ) (v ζ)) =
        DbarRegularity.dbar v := by
      ext1 z; simp [ds, dt, DbarRegularity.dbar]
    rw [e, hdN, hv1] at h
    simpa using h
  have h1 : eLpNorm (fderiv ℝ v) q μ ≤ c₁ * N := by
    refine (hC₁ v hv hb).trans ?_
    rw [hdN]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl h0)).trans (le_of_eq ?_)
    simp only [c₁]; push_cast; ring
  -- the two tangential fields
  let V₁ : ℂ → ℂ := fun z => Complex.I * z
  let V₂ : ℂ → ℂ := fun z => 1 - z ^ 2
  have hV₁ : ∀ z, HasDerivAt V₁ Complex.I z := fun z => by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  have hV₂ : ∀ z, HasDerivAt V₂ (-(2 * z)) z := fun z => by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hn : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ < 1 := fun z hz => by simpa using hz
  have b₁ : ∀ z ∈ ball (0 : ℂ) 1, ‖V₁ z‖ ≤ 2 := fun z hz => by
    have := hn z hz
    simp only [V₁, norm_mul, Complex.norm_I, one_mul]; linarith
  have b₂ : ∀ z ∈ ball (0 : ℂ) 1, ‖V₂ z‖ ≤ 2 := fun z hz => by
    have := hn z hz
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    nlinarith [norm_nonneg z]
  have b₁' : ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.I‖ ≤ 2 := fun z _ => by simp
  have b₂' : ∀ z ∈ ball (0 : ℂ) 1, ‖-(2 * z)‖ ≤ 2 := fun z hz => by
    have := hn z hz
    rw [norm_neg, norm_mul, Complex.norm_ofNat]; linarith
  have hT₁ := hC₂ f v hf hv hb hd V₁ (fun _ => Complex.I) (contDiff_const.mul contDiff_id) hV₁ b₁ b₁'
    fun z _ => ⟨1, by simp [V₁]⟩
  have hT₂ := hC₂ f v hf hv hb hd V₂ (fun z => -(2 * z)) (contDiff_const.sub (contDiff_id.pow 2)) hV₂
    b₂ b₂' fun z hz => ⟨-2 * z.im, by
      have h : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [hz, Complex.normSq_apply] at this; nlinarith
      apply Complex.ext <;> simp [V₂, pow_two] <;> nlinarith⟩
  set F₁ := fderiv ℝ fun z => fderiv ℝ v z (V₁ z) with hF₁
  set F₂ := fderiv ℝ fun z => fderiv ℝ v z (V₂ z) with hF₂
  have key : ∀ (V V' : ℂ → ℂ), (∀ z, HasDerivAt V (V' z) z) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ ≤ 2) → (∀ z ∈ ball (0 : ℂ) 1, ‖V' z‖ ≤ 2) →
      ∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ * ‖iteratedFDeriv ℝ 2 v z‖ ≤
        4 * (‖fderiv ℝ (fun y => fderiv ℝ v y (V y)) z‖ + 2 * ‖fderiv ℝ v z‖) +
          24 * ‖fderiv ℝ f z‖ := by
    intro V V' hV hb2 hb2' z hz
    have e : ‖iteratedFDeriv ℝ 2 v z‖ = ‖fderiv ℝ (fderiv ℝ v) z‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [e]
    have hfd : fderiv ℝ f z = fderiv ℝ (DbarRegularity.dbar v) z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (hd y hy).symm
    refine (norm_hess_le (fderiv ℝ (fderiv ℝ v) z) (symm_hess hv z) (V z)
      (‖fderiv ℝ (fun y => fderiv ℝ v y (V y)) z‖ + 2 * ‖fderiv ℝ v z‖) ‖fderiv ℝ f z‖
      (fun ξ => ?_) fun ξ => ?_).trans ?_
    · have h := eq_sub_of_add_eq (fderiv_field hv (hV z) ξ).symm
      rw [h]
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_mul]
      have := hb2' z hz
      calc ‖fderiv ℝ v z‖ * (‖V' z‖ * ‖ξ‖) ≤ ‖fderiv ℝ v z‖ * (2 * ‖ξ‖) := by gcongr
        _ = _ := by ring
    · rw [← fderiv_dbar hv, hfd]
      exact ContinuousLinearMap.le_opNorm _ _
    · have := mul_le_mul_of_nonneg_right (hb2 z hz) (norm_nonneg (fderiv ℝ f z))
      linarith
  have h2 : eLpNorm (iteratedFDeriv ℝ 2 v) q μ ≤ c₂ * (N + N') := by
    have hpt : ∀ᵐ z ∂μ, ‖iteratedFDeriv ℝ 2 v z‖ ≤ ‖(8 : ℝ) • ‖F₁ z‖ + (8 : ℝ) • ‖F₂ z‖ +
        ((32 : ℝ) • ‖fderiv ℝ v z‖ + (48 : ℝ) • ‖fderiv ℝ f z‖)‖ := by
      filter_upwards [hae] with z hz
      have k1 := key V₁ (fun _ => Complex.I) hV₁ b₁ b₁' z hz
      have k2 := key V₂ (fun z => -(2 * z)) hV₂ b₂ b₂' z hz
      have hH := norm_nonneg (iteratedFDeriv ℝ 2 v z)
      have n1 : 0 ≤ ‖F₁ z‖ := norm_nonneg _
      have n2 : 0 ≤ ‖F₂ z‖ := norm_nonneg _
      have n3 := norm_nonneg (fderiv ℝ v z)
      have n4 := norm_nonneg (fderiv ℝ f z)
      have hk1 : ‖V₁ z‖ * ‖iteratedFDeriv ℝ 2 v z‖ ≤ 4 * (‖F₁ z‖ + 2 * ‖fderiv ℝ v z‖) +
          24 * ‖fderiv ℝ f z‖ := k1
      have hk2 : ‖V₂ z‖ * ‖iteratedFDeriv ℝ 2 v z‖ ≤ 4 * (‖F₂ z‖ + 2 * ‖fderiv ℝ v z‖) +
          24 * ‖fderiv ℝ f z‖ := k2
      have hs : 1 / 2 ≤ ‖V₁ z‖ ∨ 1 / 2 ≤ ‖V₂ z‖ := by
        rcases le_total (1 / 2) ‖z‖ with h | h
        · left; simpa [V₁] using h
        · right
          have h' : ‖(1 : ℂ)‖ - ‖z ^ 2‖ ≤ ‖V₂ z‖ := norm_sub_norm_le _ _
          rw [norm_one, norm_pow] at h'
          nlinarith [norm_nonneg z]
      simp only [smul_eq_mul]
      rw [Real.norm_of_nonneg (by positivity)]
      rcases hs with h | h
      · have := mul_le_mul_of_nonneg_right h hH
        linarith
      · have := mul_le_mul_of_nonneg_right h hH
        linarith
    refine (eLpNorm_mono_ae hpt).trans ?_
    have hVs₁ : ContDiff ℝ ∞ V₁ := contDiff_const.mul contDiff_id
    have hVs₂ : ContDiff ℝ ∞ V₂ := contDiff_const.sub (contDiff_id.pow 2)
    have m₁ : Continuous F₁ := (hDv.clm_apply hVs₁).continuous_fderiv (by simp)
    have m₂ : Continuous F₂ := (hDv.clm_apply hVs₂).continuous_fderiv (by simp)
    have m₃ : Continuous (fderiv ℝ v) := hDv.continuous
    have m₄ : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hsm : ∀ {X : Type} [NormedAddCommGroup X] (c : ℝ≥0) (g : ℂ → X),
        eLpNorm ((c : ℝ) • fun z => ‖g z‖) q μ = c * eLpNorm g q μ := by
      intro X _ c g
      rw [eLpNorm_const_smul, eLpNorm_norm]
      congr 1
      simp
    have k := (eLpNorm_add_le (p := q) (μ := μ)
      (f := fun z => (8 : ℝ) • ‖F₁ z‖ + (8 : ℝ) • ‖F₂ z‖)
      (g := fun z => (32 : ℝ) • ‖fderiv ℝ v z‖ + (48 : ℝ) • ‖fderiv ℝ f z‖)
      (((m₁.norm.const_smul (8 : ℝ)).add (m₂.norm.const_smul (8 : ℝ))).aestronglyMeasurable)
      (((m₃.norm.const_smul (32 : ℝ)).add (m₄.norm.const_smul (48 : ℝ))).aestronglyMeasurable) hq1)
    refine k.trans ((add_le_add
      (eLpNorm_add_le (m₁.norm.const_smul (8 : ℝ)).aestronglyMeasurable
        (m₂.norm.const_smul (8 : ℝ)).aestronglyMeasurable hq1)
      (eLpNorm_add_le (m₃.norm.const_smul (32 : ℝ)).aestronglyMeasurable
        (m₄.norm.const_smul (48 : ℝ)).aestronglyMeasurable hq1)).trans ?_)
    have s1 := hsm 8 F₁
    have s2 := hsm 8 F₂
    have s3 := hsm 32 (fderiv ℝ v)
    have s4 := hsm 48 (fderiv ℝ f)
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at s1 s2 s3 s4
    rw [s1, s2, s3, s4]
    have hT : (C₂ : ℝ≥0∞) * (N' + N + eLpNorm (fderiv ℝ v) q μ) ≤ (C₂ * (1 + c₁)) * (N + N') := by
      rw [mul_assoc]
      gcongr
      calc N' + N + eLpNorm (fderiv ℝ v) q μ ≤ N' + N + c₁ * N := by gcongr
        _ ≤ N' + N + c₁ * (N + N') := by gcongr; exact le_self_add
        _ = _ := by ring
    calc _ ≤ 8 * ((C₂ * (1 + c₁)) * (N + N')) + 8 * ((C₂ * (1 + c₁)) * (N + N')) +
          (32 * (c₁ * (N + N')) + 48 * (N + N')) := by
          gcongr
          · exact hT₁.trans hT
          · exact hT₂.trans hT
          · exact h1.trans (by gcongr; exact le_self_add)
          · exact le_add_self
      _ = _ := by simp only [c₂]; push_cast; ring
  refine ⟨v, hv, hb, hdcl, h0.trans ?_, h1.trans ?_, h2.trans ?_⟩
  · gcongr
    rw [add_assoc]; exact le_self_add
  · gcongr
    calc c₁ ≤ C₀ + c₁ := le_add_self
      _ ≤ _ := le_self_add
  · gcongr
    exact le_add_self

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

private theorem solution (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧
      (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, DbarRegularity.dbar v z = f z) ∧
      eLpNorm v (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (iteratedFDeriv ℝ 2 v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :=
  disk_dbar_exists_real_boundary_estimate_aux p hp

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **The `∂̄`-equation on the unit disk with real boundary values, with `W^{1,p}` and `W^{2,p}` estimates up
to the boundary.** For `2 < p < ∞` there is `C` such that every smooth `f : ℂ → ℂ` admits a smooth
`v : ℂ → ℂ`, real on the unit circle, with `∂ₛv + i ∂ₜv = f` on the closed unit disk,
`‖v‖_p, ‖Dv‖_p ≤ C ‖f‖_p` and `‖D²v‖_p ≤ C (‖f‖_p + ‖Df‖_p)`, norms on the open unit disk. -/
theorem disk_dbar_exists_real_boundary_estimate (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧
      (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, DbarRegularity.dbar v z = f z) ∧
      eLpNorm v (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (iteratedFDeriv ℝ 2 v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  first
  | exact _root_.solution p hp
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
