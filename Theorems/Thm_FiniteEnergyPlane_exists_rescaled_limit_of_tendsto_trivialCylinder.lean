import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Definitions.Def_FiniteEnergyPlane_Compactness
import Theorems.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_loopAction_ccwLoop_eq_dlambdaEnergy
import Theorems.Thm_FiniteEnergyPlane_dlambdaEnergy_univ_eq_of_isNondegenerateEnd
import Theorems.Thm_FiniteEnergyPlane_energy_univ_eq_dlambdaEnergy_of_plane
import Theorems.Thm_FiniteEnergyPlane_exists_ne_of_isNondegenerateEnd
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_loopAction_cwLoop_eq_neg_ccwLoop
import Theorems.Thm_FiniteEnergyPlane_energyDensity_nonneg
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_families_finite
import Theorems.Thm_FiniteEnergyPlane_loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_off_finite_of_ball
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_cylInf_of_loops_near
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_cylEndAt_of_dlambdaEnergy_concentrates
import Theorems.Thm_FiniteEnergyPlane_exists_eq_singleton_of_dlambdaEnergy_eq_zero
import Theorems.Thm_FiniteEnergyPlane_loopAction_le_and_dlambdaEnergy_annulus_eq
import Theorems.Thm_FiniteEnergyPlane_trivialCylinder_loop_spec
import Theorems.Thm_JHolomorphic_contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

variable {n : ℕ}

/-- The partner index `2i ↔ 2i+1`. -/
private def pairIdx (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

private theorem pairIdx_involutive : Function.Involutive (pairIdx (n := n)) := by
  intro k
  by_cases h : (k : ℕ) % 2 = 0
  · have h' : ¬ ((k : ℕ) + 1) % 2 = 0 := by omega
    simp only [pairIdx, h, h', dite_true, dite_false]
    ext; simp
  · have h' : ((k : ℕ) - 1) % 2 = 0 := by omega
    simp only [pairIdx, h, h', dite_true, dite_false]
    ext; simp; omega

private theorem j0_add (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [j0, Pi.add_apply]; split_ifs <;> ring

private theorem j0_smul (c : ℝ) (u : V n) : j0 (c • u) = c • j0 u := by
  funext k; simp only [j0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `j0` as a continuous linear map. -/
private noncomputable def j0L : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := j0_add, map_smul' := j0_smul }

@[simp] private theorem j0L_apply (u : V n) : j0L u = j0 u := rfl

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def omegaL : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp j0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k)

private theorem omegaL_apply (u v : V n) : omegaL u v = omega0 u v := by
  simp [omegaL, omega0, dot, ContinuousLinearMap.sum_apply]

private theorem omega0_antisymm (u v : V n) : omega0 u v = -omega0 v u := by
  have e := Equiv.sum_comp (Function.Involutive.toPerm _ (pairIdx_involutive (n := n)))
    (fun k => j0 u k * v k)
  simp only [omega0, dot]
  rw [← e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.Involutive.coe_toPerm, pairIdx, j0]
  by_cases h : (k : ℕ) % 2 = 0
  · have h' : ¬ ((k : ℕ) + 1) % 2 = 0 := by omega
    simp only [h, h', if_true, if_false, dite_true, dite_false]
    have : (⟨(k : ℕ) + 1 - 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
      ext; simp
    rw [this]; ring
  · have h' : ((k : ℕ) - 1) % 2 = 0 := by omega
    simp only [h, h', if_true, if_false, dite_true, dite_false]
    have : (⟨(k : ℕ) - 1 + 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
      ext; simp; omega
    rw [this]; ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Radial scaling in the symplectization: `proj` is invariant and `a` shifts by `log c / 2`. -/
private theorem proj_aCoord_smul_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (c : ℝ) (hc : 0 < c) (y : V n) (hy : y ≠ 0) :
    proj H (c • y) = proj H y ∧ aCoord H (c • y) = aCoord H y + Real.log c / 2 := by
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 y hy
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  have e2 : ∃ r : ℝ, 0 < r ∧ H (r • (c • y)) = 1 :=
    ⟨r / c, div_pos hr0 hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hr1⟩
  have h1 : scaleToS H y = r := by
    unfold scaleToS
    rw [dif_pos e1]
    exact hru _ (Classical.choose_spec e1)
  have h2 : scaleToS H (c • y) = r / c := by
    unfold scaleToS
    rw [dif_pos e2]
    have hs2 := Classical.choose_spec e2
    have := hru (Classical.choose e2 * c) ⟨mul_pos hs2.1 hc, by rw [← smul_smul]; exact hs2.2⟩
    rw [← this, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨?_, ?_⟩
  · unfold proj
    rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc.ne']
  · unfold aCoord
    rw [h1, h2, Real.log_div hr0.ne' hc.ne']
    ring

/-- Uniform convergence on `[0, 1]` of `1`-periodic functions is uniform convergence on `ℝ`. -/
private theorem tendstoUniformly_of_periodic_aux {F : Type*} [NormedAddCommGroup F] (f : ℕ → ℝ → F)
    (g : ℝ → F) (hf : ∀ k, Function.Periodic (f k) 1) (hg : Function.Periodic g 1)
    (h : TendstoUniformlyOn f g atTop (Set.Icc 0 1)) : TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with k hk t
  have ht : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e1 : f k t = f k (Int.fract t) := by
    rw [Int.fract, ← (hf k).sub_int_mul_eq ⌊t⌋, mul_one]
  have e2 : g t = g (Int.fract t) := by
    rw [Int.fract, ← hg.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [e1, e2]
  exact hk _ ht

/-- Iterated derivatives of a `1`-periodic function are `1`-periodic. -/
private theorem periodic_iteratedDeriv_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (hf : Function.Periodic f 1) (m : ℕ) :
    Function.Periodic (iteratedDeriv m f) 1 := by
  intro t
  have h := congrFun (iteratedDeriv_comp_add_const (n := m) (f := f) (s := (1 : ℝ))) t
  rw [← h]
  congr 1
  funext x
  exact hf x

/-- Pointwise convergence from `C^∞_loc` convergence. -/
private theorem tendsto_of_tendstoCInftyLocOn_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ℕ → X → Y) (g : X → Y) (U : Set X)
    (h : JHolomorphic.TendstoCInftyLocOn f g U) (x : X) (hx : x ∈ U) :
    Tendsto (fun k => f k x) atTop (𝓝 (g x)) := by
  have h0 := (h {x} (Set.singleton_subset_iff.2 hx) isCompact_singleton 0).tendsto_at
    (Set.mem_singleton x)
  have hc := ((continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _).comp h0
  simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using hc

/-- Uniform convergence of iterated derivatives of curves from `C^∞_loc` convergence on `ℝ`. -/
private theorem tendstoUniformlyOn_iteratedDeriv_aux {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℕ → ℝ → Y) (g : ℝ → Y) (h : JHolomorphic.TendstoCInftyLocOn f g Set.univ) (m : ℕ)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun k => iteratedDeriv m (f k)) (iteratedDeriv m g) atTop K := by
  have h0 := h K (Set.subset_univ _) hK m
  have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ) Y
    (fun _ => 1)).uniformContinuous.comp_tendstoUniformlyOn h0
  have e : ∀ F : ℝ → Y, iteratedDeriv m F = fun x => iteratedFDeriv ℝ m F x (fun _ => 1) :=
    fun F => funext fun x => iteratedDeriv_eq_iteratedFDeriv
  simp only [e]
  exact hc

/-- Loop actions converge under `C¹` convergence of the loops on `[0, 1]`. -/
private theorem tendsto_loopAction_aux {n : ℕ} (F : ℕ → ℝ → V n) (F₀ : ℝ → V n) (hF0c : Continuous F₀)
    (hF1c : Continuous (deriv F₀)) (hFc : ∀ k, Continuous (F k) ∧ Continuous (deriv (F k)))
    (h0 : TendstoUniformlyOn F F₀ atTop (Set.Icc 0 1))
    (h1 : TendstoUniformlyOn (fun k => deriv (F k)) (deriv F₀) atTop (Set.Icc 0 1)) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..1, liouville (F k t) (deriv (F k) t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, liouville (F₀ t) (deriv F₀ t))) := by
  have hl : ∀ x v : V n, liouville x v = omegaL x v / 2 := fun x v => by
    rw [omegaL_apply]; rfl
  simp_rw [hl]
  set K := ‖(omegaL : V n →L[ℝ] V n →L[ℝ] ℝ)‖ with hK
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF0c.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF1c.continuousOn
  have ev0 := Metric.tendstoUniformlyOn_iff.1 h0 1 one_pos
  have ev1 := Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos
  have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => K * (A + 1) * (B + 1) / 2) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun k => ?_
    exact ((omegaL.continuous₂.comp₂ (hFc k).1 (hFc k).2).div_const 2).aestronglyMeasurable
  · filter_upwards [ev0, ev1] with k hk0 hk1
    refine Eventually.of_forall fun t ht => ?_
    have htI := hsub ht
    have hx : ‖F k t‖ ≤ A + 1 := by
      have := hk0 t htI
      rw [dist_eq_norm] at this
      have h2 := norm_sub_norm_le (F k t) (F₀ t)
      rw [norm_sub_rev] at this
      linarith [hA t htI]
    have hv : ‖deriv (F k) t‖ ≤ B + 1 := by
      have := hk1 t htI
      rw [dist_eq_norm] at this
      have h2 := norm_sub_norm_le (deriv (F k) t) (deriv F₀ t)
      rw [norm_sub_rev] at this
      linarith [hB t htI]
    rw [norm_div, Real.norm_two]
    have hKn : 0 ≤ K := norm_nonneg (omegaL (n := n))
    have := (ContinuousLinearMap.le_opNorm₂ (omegaL (n := n)) (F k t) (deriv (F k) t))
    have hA1 : 0 ≤ A + 1 := by linarith [(norm_nonneg _).trans (hA 0 ⟨le_rfl, zero_le_one⟩)]
    have : K * ‖F k t‖ * ‖deriv (F k) t‖ ≤ K * (A + 1) * (B + 1) := by
      gcongr
    linarith
  · refine Eventually.of_forall fun t ht => ?_
    have htI := hsub ht
    have ha := h0.tendsto_at htI
    have hb := h1.tendsto_at htI
    exact ((omegaL.continuous₂.tendsto _).comp (ha.prodMk_nhds hb)).div_const 2

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem lh_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem lh_ccw_periodic (R : ℝ) : Function.Periodic (ccwLoop R) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem lh_ccw_contDiff (R : ℝ) : ContDiff ℝ ∞ (ccwLoop R) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (Complex.contDiff_exp.comp (h1.mul contDiff_const))

private theorem lh_ccw_norm (s t : ℝ) (hs : 0 < s) : ‖ccwLoop s t‖ = s := by
  simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem lh_fe_mono {n : ℕ} (H : V n → ℝ) (J : V n → V n →L[ℝ] V n)
    {U U' : Set ℂ} (hsub : U' ⊆ U) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) :
    IsFiniteEnergyCurve H J U' u := by
  refine ⟨hu.1.mono hsub, fun z hz => hu.2.1 z (hsub hz), fun z hz => hu.2.2.1 z (hsub hz), ?_⟩
  refine lt_of_le_of_lt ?_ hu.2.2.2
  exact iSup₂_mono fun φ _ => lintegral_mono_set hsub

/-- `C^∞` convergence along a loop `γ` of a sequence converging on a neighbourhood of `γ`. -/
private theorem lh_loops {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ ∞ γ)
    (W : Set ℂ) (hWo : IsOpen W) (hWs : ∀ t, γ t ∈ W)
    (Vk : ℕ → ℂ → V n) (w : ℂ → V n)
    (hV : ∀ j, ContDiffOn ℝ ∞ (Vk j) W ∧ ∀ z ∈ W, Vk j z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn Vk w W) :
    (∀ j, ContDiff ℝ ∞ (loopInS H (Vk j) γ)) ∧
      ContDiff ℝ ∞ (loopInS H w γ) ∧
      ∀ m, TendstoUniformlyOn (fun j => iteratedDeriv m (loopInS H (Vk j) γ))
        (iteratedDeriv m (loopInS H w γ)) atTop (Set.Icc 0 1) := by
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hc1 := tendstoCInftyLocOn_comp (X := ℝ) (Y := ℂ) (Z := V n) isOpen_univ
    hWo (fun _ => γ) γ Vk w (fun _ => hγ.contDiffOn)
    hγ.contDiffOn (fun j => (hV j).1) hw (fun _ t _ => hWs t) (fun t _ => hWs t)
    (lh_const γ _) hconv
  have hVγ : ∀ j, ContDiff ℝ ∞ (Vk j ∘ γ) := fun j => (hV j).1.comp_contDiff hγ hWs
  have hwγ : ContDiff ℝ ∞ (w ∘ γ) := hw.comp_contDiff hγ hWs
  have hc2 := tendstoCInftyLocOn_comp (X := ℝ) (Y := V n) (Z := V n) isOpen_univ
    (isOpen_ne : IsOpen {y : V n | y ≠ 0}) (fun j => Vk j ∘ γ) (w ∘ γ) (fun _ => proj H) (proj H)
    (fun j => (hVγ j).contDiffOn) hwγ.contDiffOn (fun _ => hprojs) hprojs
    (fun j t _ => (hV j).2 _ (hWs t)) (fun t _ => hw0 _ (hWs t)) hc1 (lh_const _ _)
  refine ⟨fun j => hprojs.comp_contDiff (hVγ j) fun t => (hV j).2 _ (hWs t),
    hprojs.comp_contDiff hwγ fun t => hw0 _ (hWs t), fun m => ?_⟩
  exact tendstoUniformlyOn_iteratedDeriv_aux _ _ hc2 m _ (isCompact_Icc (a := (0 : ℝ)) (b := 1))

/-- Loop actions converge along a sequence converging near the loop. -/
private theorem lh_tendsto_loopAction {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ ∞ γ)
    (W : Set ℂ) (hWo : IsOpen W) (hWs : ∀ t, γ t ∈ W)
    (Vk : ℕ → ℂ → V n) (w : ℂ → V n)
    (hV : ∀ j, ContDiffOn ℝ ∞ (Vk j) W ∧ ∀ z ∈ W, Vk j z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn Vk w W) :
    Tendsto (fun j => loopAction H (Vk j) γ) atTop (𝓝 (loopAction H w γ)) := by
  obtain ⟨hsm, hsm0, hun⟩ := lh_loops H hH J hJ γ hγ W hWo hWs Vk w hV hw hw0 hconv
  exact tendsto_loopAction_aux (fun j => loopInS H (Vk j) γ)
      (loopInS H w γ) hsm0.continuous (hsm0.continuous_deriv (by simp))
      (fun j => ⟨(hsm j).continuous, (hsm j).continuous_deriv (by simp)⟩)
      (by simpa using hun 0) (by simpa [iteratedDeriv_one] using hun 1)

/-- Restriction of a `C^∞_loc` convergence to a smaller set. -/
private theorem lh_conv_mono {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O O' : Set X}
    (h : O' ⊆ O) (hc : JHolomorphic.TendstoCInftyLocOn f g O) :
    JHolomorphic.TendstoCInftyLocOn f g O' :=
  fun K hK hKc m => hc K (hK.trans h) hKc m

/-- `C^∞_loc` convergence passes to subsequences. -/
private theorem lh_conv_subseq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    JHolomorphic.TendstoCInftyLocOn (fun k => f (φ k)) g O := fun K hK hKc m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    hφ.eventually (Metric.tendstoUniformlyOn_iff.1 (hc K hK hKc m) ε hε)

/-- Pointwise convergence and convergence of first derivatives. -/
private theorem lh_conv_pointwise {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) {z : X} (hz : z ∈ O) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) ∧
      Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ g z)) := by
  have hsub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 hz
  have h0 := (hc {z} hsub isCompact_singleton 0).tendsto_at (Set.mem_singleton z)
  have h1 := (hc {z} hsub isCompact_singleton 1).tendsto_at (Set.mem_singleton z)
  constructor
  · have := (continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _ |>.comp h0
    simpa [Function.comp_def] using this
  · have := (continuousMultilinearCurryFin1 ℝ X Y).continuous.tendsto _ |>.comp h1
    have e : ∀ F : X → Y, continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 F z) =
        fderiv ℝ F z := by
      intro F; ext v; simp [iteratedFDeriv_one_apply]
    simpa [Function.comp_def, e] using this

/-! ### Scalar multiples -/

private theorem lh_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (c : ℝ) (hc : 0 < c) :
    IsFiniteEnergyCurve H J U (fun z => c • u z) ∧
      (∀ z ∈ U, proj H (c • u z) = proj H (u z)) ∧
      (∀ z ∈ U, aCoord H (c • u z) = aCoord H (u z) + Real.log c / 2) ∧
      (∀ z ∈ U, gradNorm H (fun z => c • u z) z = gradNorm H u z) ∧
      (energy H U (fun z => c • u z) = energy H U u) ∧
      dlambdaEnergy H U (fun z => c • u z) = dlambdaEnergy H U u := by
  have hres := rescale_isFiniteEnergyCurve H hH J hJ U hU u hu 0 1 one_pos c hc
  have e1 : (fun w : ℂ => (0 : ℂ) + (1 : ℝ) • w) = id := by funext w; simp
  simp only [zero_add, one_smul, Set.setOf_mem_eq] at hres
  obtain ⟨h1, h2, h3, h4⟩ := hres
  refine ⟨h1, fun z hz => (proj_aCoord_smul_aux H hH c hc _ (hu.2.1 z hz)).1, h2, ?_, ?_, ?_⟩
  · intro z hz
    have := h3 z hz
    simpa using this
  · exact (h4 U subset_rfl hU.measurableSet).1
  · exact (h4 U subset_rfl hU.measurableSet).2

/-- The loop of `c • u` is the loop of `u`. -/
private theorem lh_loopInS_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V n) (c : ℝ) (hc : 0 < c) (γ : ℝ → ℂ) (h0 : ∀ t, u (γ t) ≠ 0) :
    loopInS H (fun z => c • u z) γ = loopInS H u γ := by
  funext t
  exact (proj_aCoord_smul_aux H hH c hc _ (h0 t)).1

private theorem lh_loopAction_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V n) (c : ℝ) (hc : 0 < c) (γ : ℝ → ℂ) (h0 : ∀ t, u (γ t) ≠ 0) :
    loopAction H (fun z => c • u z) γ = loopAction H u γ := by
  simp only [loopAction, lh_loopInS_smul H hH u c hc γ h0]

/-- `C^∞_loc` convergence of `cₖ • vₖ` from convergence of `vₖ` and `cₖ`. -/
private theorem lh_conv_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hO : IsOpen O) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O) (hg : ContDiffOn ℝ ∞ g O)
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) :
    JHolomorphic.TendstoCInftyLocOn (fun k z => a k • f k z) (fun z => a₀ • g z) O := by
  intro K hK hKc m
  have hat : ∀ (F : X → Y), ContDiffOn ℝ ∞ F O → ∀ b : ℝ, ∀ x ∈ K,
      iteratedFDeriv ℝ m (fun z => b • F z) x = b • iteratedFDeriv ℝ m F x := by
    intro F hF b x hx
    have hFa : ContDiffAt ℝ m F x :=
      ((hF x (hK hx)).contDiffAt (hO.mem_nhds (hK hx))).of_le (by exact_mod_cast le_top)
    exact iteratedFDeriv_const_smul_apply hFa
  have hGc : ContinuousOn (iteratedFDeriv ℝ m g) K := by
    have h0 := hg.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top) hO.uniqueDiffOn
    exact (h0.congr (fun x hx => (iteratedFDerivWithin_of_isOpen m hO hx).symm)).mono hK
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hGc
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hu := Metric.tendstoUniformlyOn_iff.1 (hc K hK hKc m)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hA : 0 < |a₀| + 1 := by positivity
  have h1 := hu (ε / (2 * (|a₀| + 1))) (by positivity)
  have h2 : ∀ᶠ k in atTop, |a k - a₀| < ε / (2 * (max B 0 + 1)) := by
    have := (Metric.tendsto_nhds.1 ha) (ε / (2 * (max B 0 + 1))) (by positivity)
    simpa [Real.dist_eq] using this
  have h3 : ∀ᶠ k in atTop, |a k - a₀| < 1 := by
    have := (Metric.tendsto_nhds.1 ha) 1 one_pos
    simpa [Real.dist_eq] using this
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3 x hx
  rw [hat _ (hf k) _ x hx, hat _ hg _ x hx, dist_eq_norm]
  have hk1' := hk1 x hx
  rw [dist_eq_norm, norm_sub_rev] at hk1'
  have hak : |a k| ≤ |a₀| + 1 := by
    have := abs_sub_abs_le_abs_sub (a k) a₀
    linarith
  have hGx : ‖iteratedFDeriv ℝ m g x‖ ≤ max B 0 + 1 := by
    have := hB x hx
    linarith [le_max_left B 0]
  have e : a₀ • iteratedFDeriv ℝ m g x - a k • iteratedFDeriv ℝ m (f k) x =
      a k • (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m (f k) x) +
        (a₀ - a k) • iteratedFDeriv ℝ m g x := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  have e1 : ‖a k • (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m (f k) x)‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    calc |a k| * ‖iteratedFDeriv ℝ m (f k) x - iteratedFDeriv ℝ m g x‖
        ≤ (|a₀| + 1) * (ε / (2 * (|a₀| + 1))) := by
          exact mul_le_mul hak hk1'.le (norm_nonneg _) hA.le
      _ = ε / 2 := by field_simp
  have e2 : ‖(a₀ - a k) • iteratedFDeriv ℝ m g x‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hB1 : 0 < max B 0 + 1 := by positivity
    calc |a k - a₀| * ‖iteratedFDeriv ℝ m g x‖
        ≤ |a k - a₀| * (max B 0 + 1) := mul_le_mul_of_nonneg_left hGx (abs_nonneg _)
      _ < ε / (2 * (max B 0 + 1)) * (max B 0 + 1) := mul_lt_mul_of_pos_right hk2 hB1
      _ = ε / 2 := by field_simp
  calc _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- `∫_ℂ u*dλ` splits at the unit circle. -/
private theorem lh_dlambda_split {n : ℕ} (H : V n → ℝ) (w : ℂ → V n) :
    dlambdaEnergy H Set.univ w =
      dlambdaEnergy H (ball 0 1) w + dlambdaEnergy H {z | 1 < ‖z‖} w := by
  have hext : MeasurableSet {z : ℂ | 1 < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hnull : volume (sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere _ _ _
  have hae : (Set.univ : Set ℂ) =ᵐ[volume] ((ball 0 1 ∪ {z : ℂ | 1 < ‖z‖} : Set ℂ)) := by
    have hsub : (Set.univ \ (ball (0 : ℂ) 1 ∪ {z : ℂ | 1 < ‖z‖})) ⊆ sphere (0 : ℂ) 1 := by
      intro z hz
      have h1 : ¬ ‖z‖ < 1 := fun h => hz.2 (Or.inl (mem_ball_zero_iff.2 h))
      have h2 : ¬ 1 < ‖z‖ := fun h => hz.2 (Or.inr h)
      exact mem_sphere_zero_iff_norm.2 (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
    refine (ae_eq_set.2 ⟨measure_mono_null hsub hnull, ?_⟩)
    simp
  have hdisj : Disjoint (ball (0 : ℂ) 1) {z : ℂ | 1 < ‖z‖} := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h1 := mem_ball_zero_iff.1 hz
    have h2 : 1 < ‖z‖ := hz'
    linarith
  unfold dlambdaEnergy
  rw [setLIntegral_congr hae, lintegral_union hext hdisj]

/-! ### Planes in `Θ` -/

section Theta

variable (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
  (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
  {P : ReebOrbit H} {K : Set (V 1)} {γ : ℝ} {u : ℂ → V 1}

include hH hJ in
/-- A plane in `Θ` has energy and total `dλ`-energy `P.T`. -/
private theorem lh_energy (hu : u ∈ fastPlaneSet H J P K γ) :
    energy H Set.univ u = ENNReal.ofReal P.T ∧ dlambdaEnergy H Set.univ u = ENNReal.ofReal P.T := by
  obtain ⟨hf, hnd, -, -⟩ := hu
  have h1 := dlambdaEnergy_univ_eq_of_isNondegenerateEnd H hH J hJ u hf.1 P hnd
  have h2 := energy_univ_eq_dlambdaEnergy_of_plane H hH J hJ u hf.1
    (exists_ne_of_isNondegenerateEnd H u cylInf P (by norm_num) hnd)
  exact ⟨h2.trans h1, h1⟩

include hH hJ in
/-- Actions of a plane in `Θ`: at most `P.T`, at least `P.T - γ` for `ρ ≥ 1`, equal at `ρ = 1`. -/
private theorem lh_action (hu : u ∈ fastPlaneSet H J P K γ) (hγ₀ : 0 < γ) (hγT : γ < P.T) :
    (∀ ρ, 0 < ρ → loopAction H u (ccwLoop ρ) ≤ P.T) ∧
      loopAction H u (ccwLoop 1) = P.T - γ ∧
      ∀ ρ, 1 ≤ ρ → P.T - γ ≤ loopAction H u (ccwLoop ρ) := by
  have htot := (lh_energy H hH J hJ hu).2
  have hfe := hu.1.1
  have hle : ∀ ρ, dlambdaEnergy H (ball 0 ρ) u ≤ ENNReal.ofReal P.T := fun ρ => by
    rw [← htot]; exact lintegral_mono_set (Set.subset_univ _)
  have hfin : ∀ ρ, dlambdaEnergy H (ball 0 ρ) u ≠ ⊤ := fun ρ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle ρ)
  have h1 : loopAction H u (ccwLoop 1) = P.T - γ := by
    rw [loopAction_ccwLoop_eq_dlambdaEnergy H hH J hJ u hfe 1 one_pos]
    have hsplit := lh_dlambda_split H u
    rw [htot, hu.2.2.2] at hsplit
    have h3 : ENNReal.ofReal P.T = ENNReal.ofReal (P.T - γ) + ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_add (by linarith) hγ₀.le]
      congr 1; ring
    rw [h3] at hsplit
    have h4 := (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 hsplit
    rw [← h4, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨fun ρ hρ => ?_, h1, fun ρ hρ => ?_⟩
  · rw [loopAction_ccwLoop_eq_dlambdaEnergy H hH J hJ u hfe ρ hρ]
    exact ENNReal.toReal_le_of_le_ofReal P.T_pos.le (hle ρ)
  · rw [← h1, loopAction_ccwLoop_eq_dlambdaEnergy H hH J hJ u hfe 1 one_pos,
      loopAction_ccwLoop_eq_dlambdaEnergy H hH J hJ u hfe ρ (by linarith)]
    exact ENNReal.toReal_mono (hfin ρ) (lintegral_mono_set (ball_subset_ball hρ))

end Theta

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem rl_dlambda_le {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (S : Set ℂ) (hS : S ⊆ U) :
    dlambdaEnergy H S u ≤ energy H U u :=
  (lintegral_mono_set hS).trans (energyDensity_nonneg H hH J hJ U hU u hu).2.2.1

/-- Action of a circle bounding a closed disk in the domain. -/
private theorem rl_disk_action {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : closedBall z₀ ρ ⊆ U) :
    loopAction H u (fun t => z₀ + ccwLoop ρ t) = (dlambdaEnergy H (ball z₀ ρ) u).toReal :=
  loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset H hH J hJ U hU u hu z₀ ρ hρ hsub

/-- Loop data along a sequence converging near the loop, with the domains only eventually
containing it. -/
private theorem rl_loops_ev {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ 1)
    (W : Set ℂ) (hWo : IsOpen W) (hWs : ∀ t, γ t ∈ W)
    (Vk : ℕ → ℂ → V n) (w : ℂ → V n)
    (hV : ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (Vk j) W ∧ ∀ z ∈ W, Vk j z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hconv : JHolomorphic.TendstoCInftyLocOn Vk w W) :
    Tendsto (fun j => loopAction H (Vk j) γ) atTop (𝓝 (loopAction H w γ)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ t, ‖loopInS H (Vk j) γ t - loopInS H w γ t‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hV
  have hV' : ∀ j, ContDiffOn ℝ ∞ (Vk (j + N)) W ∧ ∀ z ∈ W, Vk (j + N) z ≠ 0 := fun j =>
    hN _ (Nat.le_add_left _ _)
  have hc' := lh_conv_subseq hconv (tendsto_add_atTop_nat N)
  constructor
  · exact (tendsto_add_atTop_iff_nat N).1
      (lh_tendsto_loopAction H hH J hJ γ hγ W hWo hWs (fun j => Vk (j + N)) w hV' hw hw0 hc')
  · intro ε hε
    obtain ⟨-, -, hun⟩ := lh_loops H hH J hJ γ hγ W hWo hWs (fun j => Vk (j + N)) w hV' hw hw0 hc'
    have hun0 := hun 0
    simp only [iteratedDeriv_zero] at hun0
    have hp : ∀ F : ℂ → V n, Function.Periodic (loopInS H F γ) 1 := fun F t => by
      simp only [loopInS, hper t]
    have huni := tendstoUniformly_of_periodic_aux _ _ (fun k => hp _) (hp w) hun0
    have h := Metric.tendstoUniformly_iff.1 huni ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (M + N)] with j hj t
    have h1 := hM (j - N) (by omega) t
    rw [show j - N + N = j by omega, dist_comm, dist_eq_norm] at h1
    exact h1

private theorem rl_circle_contDiff (z₀ : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (fun t => z₀ + ccwLoop ρ t) :=
  contDiff_const.add (lh_ccw_contDiff ρ)

private theorem rl_circle_periodic (z₀ : ℂ) (ρ : ℝ) : Function.Periodic (fun t => z₀ + ccwLoop ρ t) 1 :=
  fun t => by simp only [lh_ccw_periodic ρ t]

/-- A positive number below all periods at most `C` and all differences of distinct such periods. -/
private theorem rl_exists_gap {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) :
    ∃ e : ℝ, 0 < e ∧ (∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T) ∧
      ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T| := by
  classical
  obtain ⟨N, Q, -, -, -, hall, -⟩ := exists_reebOrbit_families_finite H hH C hnd
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i, e < (Q i).T := eventually_all.2 fun i =>
    nhdsWithin_le_nhds (gt_mem_nhds (Q i).T_pos)
  have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i j, (Q i).T ≠ (Q j).T → e < |(Q i).T - (Q j).T| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : (Q i).T = (Q j).T
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))] with e he _
      exact he
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨e, he0, fun R hR => ?_, fun R₁ R₂ h₁ h₂ hne => ?_⟩
  · obtain ⟨i, hi, -⟩ := hall R hR
    rw [← hi]; exact he1 i
  · obtain ⟨i, hi, -⟩ := hall R₁ h₁
    obtain ⟨j, hj, -⟩ := hall R₂ h₂
    rw [← hi, ← hj] at hne ⊢
    exact he2 i j hne

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- An almost smallest disk carrying the area `m`. -/
private theorem rm_choice {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1) u) (m : ℝ) (hm : 0 < m)
    (hne : ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 (1 / 4)) u) :
    ∃ (δ : ℝ) (z : ℂ), 0 < δ ∧ δ ≤ 1 / 4 ∧ ‖z‖ ≤ 1 / 2 ∧
      ENNReal.ofReal m ≤ dlambdaEnergy H (ball z δ) u ∧
      (∀ z' : ℂ, ‖z'‖ ≤ 1 / 2 → dlambdaEnergy H (ball z' (δ / 2)) u < ENNReal.ofReal m) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 r) u → δ < 2 * r := by
  set S : Set ℝ := {δ | 0 < δ ∧ δ ≤ 1 / 4 ∧ ∃ z : ℂ, ‖z‖ ≤ 1 / 2 ∧
    ENNReal.ofReal m ≤ dlambdaEnergy H (ball z δ) u} with hS
  have hmem : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 r) u → r ∈ S :=
    fun r h1 h2 h3 => ⟨h1, h2, 0, by simp, h3⟩
  have hSne : S.Nonempty := ⟨1 / 4, hmem _ (by norm_num) le_rfl hne⟩
  have hfin : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (dlambdaDensity H u z) ≠ ⊤ :=
    ((rl_dlambda_le H hH J hJ _ isOpen_ball u hu _ subset_rfl).trans_lt hu.2.2.2).ne
  obtain ⟨κ, hκ, hκs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.2 hm).ne'
  -- the radii in `S` are bounded below
  have hvol : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ 2) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_pow 2).tendsto (ENNReal.ofReal 0) |>.comp
        (ENNReal.continuous_ofReal.tendsto 0)
      simpa [Function.comp_def] using this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr ENNReal.coe_ne_top)
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.eventually_nhds_iff.1 (hvol.eventually (gt_mem_nhds hκ))
  have hlow : ∀ δ ∈ S, r₀ ≤ δ := by
    rintro δ ⟨h0, h4, z, hz, hδ⟩
    by_contra hlt
    push_neg at hlt
    have hsub : ball z δ ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hv : volume.restrict (ball (0 : ℂ) 1) (ball z δ) < κ := by
      refine (Measure.restrict_apply_le _ _).trans_lt ?_
      rw [Complex.volume_ball]
      exact hr₀s (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact hlt)
    have h1 := hκs _ hv
    rw [Measure.restrict_restrict measurableSet_ball, Set.inter_eq_self_of_subset_left hsub] at h1
    exact absurd hδ (not_le.2 h1)
  have hbdd : BddBelow S := ⟨r₀, hlow⟩
  have hσ : 0 < sInf S := hr₀.trans_le (le_csInf hSne hlow)
  obtain ⟨δ, hδS, hδ⟩ := exists_lt_of_csInf_lt hSne (show sInf S < 2 * sInf S by linarith)
  obtain ⟨h0, h4, z, hz, hm'⟩ := hδS
  refine ⟨δ, z, h0, h4, hz, hm', fun z' hz' => ?_, fun r h1 h2 h3 => ?_⟩
  · by_contra hcon
    have h5 : δ / 2 ∈ S := ⟨half_pos h0, by linarith, z', hz', not_lt.1 hcon⟩
    have := csInf_le hbdd h5
    linarith
  · have := csInf_le hbdd (hmem r h1 h2 h3)
    linarith

/-- Zero `dλ`-energy: the action does not increase on concentric circles. -/
private theorem rm_annulus {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (h0 : dlambdaEnergy H U u = 0) (z₁ : ℂ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hsub : ∀ z, a ≤ ‖z - z₁‖ → z ∈ U) :
    loopAction H u (fun t => z₁ + ccwLoop b t) ≤ loopAction H u (fun t => z₁ + ccwLoop a t) := by
  obtain ⟨hfe, -, -, hen⟩ := rescale_isFiniteEnergyCurve H hH J hJ U hU u hu z₁ 1 one_pos 1 one_pos
  simp only [one_smul] at hfe hen
  have hUo : IsOpen {w : ℂ | z₁ + w ∈ U} := hU.preimage (continuous_const.add continuous_id)
  have hs : ∀ z : ℂ, a ≤ ‖z‖ → z ∈ {w : ℂ | z₁ + w ∈ U} := fun z hz => hsub _ (by simpa using hz)
  obtain ⟨-, h2⟩ := loopAction_le_and_dlambdaEnergy_annulus_eq H hH J hJ _ hUo _ hfe a b ha hab
    (fun z hz _ => hs z hz)
  have h3 := (hen U subset_rfl hU.measurableSet).2
  have h4 : dlambdaEnergy H (ball 0 b \ ball 0 a) (fun w => u (z₁ + w)) = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← h0, ← h3]
    refine lintegral_mono_set fun z hz => hs z ?_
    simpa using hz.2
  rw [h4] at h2
  have h5 := ENNReal.ofReal_eq_zero.1 h2.symm
  have h6 : ∀ r, loopAction H (fun w => u (z₁ + w)) (ccwLoop r) =
      loopAction H u (fun t => z₁ + ccwLoop r t) := fun r => rfl
  rw [h6, h6] at h5
  linarith

private theorem exists_rescaled_limit_of_tendsto_trivialCylinder_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsFiniteEnergyCurve H J (ball 0 1) (u n))
    (hE : ∀ n, energy H (ball 0 1) (u n) ≤ ENNReal.ofReal C)
    (hconv : JHolomorphic.TendstoCInftyLocOn u (trivialCylinder P) (ball 0 1 \ {0})) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1),
      Tendsto z atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < δ n) ∧
      JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
        (Γ : Set ℂ)ᶜ ∧
      IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v ∧ IsNondegenerateEnd H v cylInf P 1 ∧
      0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v ∧
      ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1) := by
  classical
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set W : Set ℂ := ball 0 1 \ {0} with hWdef
  have hWo : IsOpen W := isOpen_ball.sdiff isClosed_singleton
  have hWb : W ⊆ ball 0 1 := Set.diff_subset
  -- the trivial cylinder
  have hF0 : ∀ z ∈ W, trivialCylinder P z ≠ 0 := fun z hz => by
    have := ((trivialCylinder_loop_spec H hH P 1 1 one_ne_zero).1 z hz.2).1
    simpa using this
  have hFs : ContDiffOn ℝ ∞ (trivialCylinder P) W :=
    (JHolomorphic.contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv hWo u
      (fun k => (hu k).1.mono hWb) (trivialCylinder P)
      (fun z hz => (lh_conv_pointwise hconv hz).1)
      (fun m => iteratedFDeriv ℝ m (trivialCylinder P))
      (fun m => (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).2
        fun K hK hKc => hconv K hK hKc m)).1
  have hFloop : ∀ r : ℝ, 0 < r → ∃ c' : ℝ, (∀ t, loopInS H (trivialCylinder P) (ccwLoop r) t =
      P.x (P.T * t + c')) ∧ loopAction H (trivialCylinder P) (ccwLoop r) = P.T := by
    intro r hr
    obtain ⟨-, c', h1, h2⟩ := trivialCylinder_loop_spec H hH P 1 (r : ℂ) (by exact_mod_cast hr.ne')
    have h3 : loopInS H (fun z => trivialCylinder P ((r : ℂ) * z ^ (1 : ℤ))) (ccwLoop 1) =
        loopInS H (trivialCylinder P) (ccwLoop r) := by
      funext t
      simp only [loopInS, zpow_one, ccwLoop, Complex.ofReal_one, one_mul]
    refine ⟨c', fun t => ?_, ?_⟩
    · rw [← h3, h1]; simp
    · simp only [loopAction, h3] at h2 ⊢
      simpa using h2
  have hcW : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t, ccwLoop r t ∈ W := fun r hr t => by
    have hn := lh_ccw_norm r t hr.1
    refine ⟨by rw [mem_ball_zero_iff, hn]; exact hr.2, fun h => ?_⟩
    have h' : ccwLoop r t = 0 := h
    rw [h', norm_zero] at hn
    exact hr.1.ne hn
  -- areas of concentric disks
  have hdle : ∀ k, ∀ S ⊆ ball (0 : ℂ) 1, dlambdaEnergy H S (u k) ≤ ENNReal.ofReal C :=
    fun k S hS => (rl_dlambda_le H hH J hJ _ isOpen_ball (u k) (hu k) S hS).trans (hE k)
  have hdfin : ∀ k, ∀ S ⊆ ball (0 : ℂ) 1, dlambdaEnergy H S (u k) ≠ ⊤ := fun k S hS =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdle k S hS)
  have hA : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k => dlambdaEnergy H (ball 0 r) (u k)) atTop
      (𝓝 (ENNReal.ofReal P.T)) := by
    intro r hr
    have h1 := (rl_loops_ev H hH J hJ (ccwLoop r) (lh_ccw_contDiff r) (lh_ccw_periodic r) W hWo
      (hcW r hr) u (trivialCylinder P)
      (Eventually.of_forall fun k => ⟨(hu k).1.mono hWb, fun z hz => (hu k).2.1 z (hWb hz)⟩)
      hFs hF0 hconv).1
    rw [(hFloop r hr.1).choose_spec.2] at h1
    refine (ENNReal.tendsto_ofReal h1).congr fun k => ?_
    have h2 := rl_disk_action H hH J hJ _ isOpen_ball (u k) (hu k) 0 r hr.1
      (closedBall_subset_ball hr.2)
    simp only [zero_add] at h2
    have h3 : (fun t => ccwLoop r t) = ccwLoop r := rfl
    rw [h3] at h2
    rw [h2, ENNReal.ofReal_toReal (hdfin k _ (ball_subset_ball hr.2.le))]
  have hPC : P.T ≤ C := by
    have h1 := le_of_tendsto' (hA (1 / 2) ⟨by norm_num, by norm_num⟩)
      (fun k => hdle k _ (ball_subset_ball (by norm_num)))
    rcases (ENNReal.ofReal_le_ofReal_iff').1 h1 with h | h
    · exact h
    · exact absurd h (not_le.2 P.T_pos)
  -- the constants
  obtain ⟨e, he, he₁, he₂⟩ := rl_exists_gap H hH C hnd
  have heT : e < P.T := he₁ P hPC
  set m : ℝ := P.T - e / 2 with hm
  have hm0 : 0 < m := by linarith
  have hmT : ENNReal.ofReal m < ENNReal.ofReal P.T :=
    (ENNReal.ofReal_lt_ofReal_iff P.T_pos).2 (by linarith)
  -- the choice of the disks
  have hch : ∀ k, ∃ (δ : ℝ) (z : ℂ), ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 (1 / 4)) (u k) →
      0 < δ ∧ δ ≤ 1 / 4 ∧ ‖z‖ ≤ 1 / 2 ∧ ENNReal.ofReal m ≤ dlambdaEnergy H (ball z δ) (u k) ∧
      (∀ z' : ℂ, ‖z'‖ ≤ 1 / 2 → dlambdaEnergy H (ball z' (δ / 2)) (u k) < ENNReal.ofReal m) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 r) (u k) →
        δ < 2 * r := by
    intro k
    by_cases h : ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 (1 / 4)) (u k)
    · obtain ⟨δ, z, h'⟩ := rm_choice H hH J hJ (u k) (hu k) m hm0 h
      exact ⟨δ, z, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose δ z hδz using hch
  have hmev : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
      ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 r) (u k) := fun r hr =>
    ((hA r hr).eventually (lt_mem_nhds hmT)).mono fun k hk => hk.le
  have hev0 := hmev (1 / 4) ⟨by norm_num, by norm_num⟩
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hr : min (ε / 2) (1 / 4) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    filter_upwards [hev0, hmev _ hr] with k h0 h1
    obtain ⟨hpos, -, -, -, -, h2⟩ := hδz k h0
    have h3 := h2 _ hr.1 (min_le_right _ _) h1
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith [min_le_left (ε / 2) (1 / 4)]
  have hzlim : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set r : ℝ := min (ε / 2) (1 / 4) with hrdef
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    -- the area of the annulus is small
    have hsm : Tendsto (fun k => dlambdaEnergy H (ball 0 (4 / 5)) (u k) - dlambdaEnergy H (ball 0 r) (u k))
        atTop (𝓝 (ENNReal.ofReal P.T - ENNReal.ofReal P.T)) :=
      ENNReal.Tendsto.sub (hA _ ⟨by norm_num, by norm_num⟩) (hA r hr) (Or.inl ENNReal.ofReal_ne_top)
    rw [tsub_self] at hsm
    filter_upwards [hev0, hsm.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hm0)),
      hδlim.eventually (gt_mem_nhds hr.1)] with k h0 h1 h2
    obtain ⟨hpos, h4, hz2, hmz, -, -⟩ := hδz k h0
    rw [dist_zero_right]
    by_contra hcon
    push_neg at hcon
    have hr4 : r ≤ 1 / 4 := min_le_right _ _
    have hrε : r ≤ ε / 2 := min_le_left _ _
    have hsub : ball (z k) (δ k) ⊆ ball 0 (4 / 5) \ ball 0 r := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h5 := norm_sub_norm_le (z k) y
      have h6 := norm_sub_norm_le y (z k)
      rw [norm_sub_rev] at h5
      refine ⟨mem_ball_zero_iff.2 (by linarith), fun h => ?_⟩
      have := mem_ball_zero_iff.1 h
      linarith
    have h7 : dlambdaEnergy H (ball 0 (4 / 5) \ ball 0 r) (u k) =
        dlambdaEnergy H (ball 0 (4 / 5)) (u k) - dlambdaEnergy H (ball 0 r) (u k) := by
      have h8 := lintegral_inter_add_diff (μ := volume)
        (fun z => ENNReal.ofReal (dlambdaDensity H (u k) z)) (ball (0 : ℂ) (4 / 5))
        (measurableSet_ball (x := (0 : ℂ)) (ε := r))
      rw [Set.inter_eq_self_of_subset_right (ball_subset_ball (by linarith))] at h8
      exact ENNReal.eq_sub_of_add_eq (hdfin k _ (ball_subset_ball hr.2.le))
        (by rw [add_comm]; exact h8)
    have h9 := hmz.trans (lintegral_mono_set hsub)
    change _ ≤ dlambdaEnergy H (ball 0 (4 / 5) \ ball 0 r) (u k) at h9
    rw [h7] at h9
    exact absurd h1 (not_lt.2 h9)
  -- pass to a tail
  have hT' : ENNReal.ofReal P.T < ENNReal.ofReal (P.T + e / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev0.and
    (((hA (4 / 5) ⟨by norm_num, by norm_num⟩).eventually (gt_mem_nhds hT')).and
      (hzlim.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1 / 4)))))
  set u' : ℕ → ℂ → V 1 := fun k => u (k + N) with hu'
  set d : ℕ → ℝ := fun k => δ (k + N) with hd
  set y : ℕ → ℂ := fun k => z (k + N) with hy
  have hNk : ∀ k, _ := fun k => hN (k + N) (Nat.le_add_left _ _)
  have hdy := fun k => hδz (k + N) (hNk k).1
  have hd0 : ∀ k, 0 < d k := fun k => (hdy k).1
  have hd4 : ∀ k, d k ≤ 1 / 4 := fun k => (hdy k).2.1
  have hy4 : ∀ k, ‖y k‖ < 1 / 4 := fun k => (hNk k).2.2
  have hdlim : Tendsto d atTop (𝓝 0) := hδlim.comp (tendsto_add_atTop_nat N)
  have hylim : Tendsto y atTop (𝓝 0) := hzlim.comp (tendsto_add_atTop_nat N)
  have hconv' : JHolomorphic.TendstoCInftyLocOn u' (trivialCylinder P) W :=
    lh_conv_subseq hconv (tendsto_add_atTop_nat N)
  -- the rescaled maps
  set R : ℕ → ℝ := fun k => (2 * d k)⁻¹ with hRdef
  have hR0 : ∀ k, 0 < R k := fun k => inv_pos.2 (by linarith [hd0 k])
  have hdR : ∀ k, d k * R k = 1 / 2 := fun k => by
    simp only [hRdef]
    have := (hd0 k).ne'
    field_simp
  have hRlim : Tendsto R atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
    · simpa using hdlim.const_mul 2
    · exact mul_pos two_pos (hd0 k)
  set v : ℕ → ℂ → V 1 := fun k w => u' k (y k + (d k : ℂ) * w) with hv
  have hres := fun k => rescale_isFiniteEnergyCurve H hH J hJ (ball 0 1) isOpen_ball (u' k)
    (hu _) (y k) (d k) (hd0 k) 1 one_pos
  simp only [one_smul, Complex.real_smul] at hres
  have hin : ∀ k (w : ℂ), ‖w‖ < R k → ‖y k + (d k : ℂ) * w‖ < 3 / 4 := fun k w hw => by
    have h1 : ‖(d k : ℂ) * w‖ = d k * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 k).le]
    have h2 := mul_lt_mul_of_pos_left hw (hd0 k)
    rw [hdR] at h2
    have h3 := norm_add_le (y k) ((d k : ℂ) * w)
    rw [h1] at h3
    linarith [hy4 k]
  have hballs : ∀ k, ball (0 : ℂ) (R k) ⊆ {w : ℂ | y k + (d k : ℂ) * w ∈ ball (0 : ℂ) 1} :=
    fun k w hw => mem_ball_zero_iff.2 ((hin k w (mem_ball_zero_iff.1 hw)).trans (by norm_num))
  have hvfe : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (v k) := fun k =>
    lh_fe_mono H J (hballs k) _ (hres k).1
  have hvE : ∀ k, energy H (ball 0 (R k)) (v k) ≤ ENNReal.ofReal C := fun k =>
    (iSup₂_mono fun _ _ => lintegral_mono_set (hballs k)).trans
      (((hres k).2.2.2 _ subset_rfl measurableSet_ball).1.le.trans (hE _))
  -- areas of the rescaled maps
  have hpre : ∀ k (a : ℂ) (ρ : ℝ), {w : ℂ | y k + (d k : ℂ) * w ∈ ball (y k + (d k : ℂ) * a) (d k * ρ)} =
      ball a ρ := fun k a ρ => by
    ext w
    have h1 : y k + (d k : ℂ) * w - (y k + (d k : ℂ) * a) = (d k : ℂ) * (w - a) := by ring
    rw [Set.mem_setOf_eq, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, h1, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hd0 k).le]
    exact mul_lt_mul_iff_right₀ (hd0 k)
  have harea : ∀ k (a : ℂ) (ρ : ℝ), ball (y k + (d k : ℂ) * a) (d k * ρ) ⊆ ball 0 1 →
      dlambdaEnergy H (ball a ρ) (v k) =
        dlambdaEnergy H (ball (y k + (d k : ℂ) * a) (d k * ρ)) (u' k) := fun k a ρ hs => by
    have := ((hres k).2.2.2 _ hs measurableSet_ball).2
    rw [hpre] at this
    exact this
  have hunit : ∀ k, ball (y k) (d k) ⊆ ball 0 1 := fun k => ball_subset_ball' (by
    rw [dist_zero_right]; linarith [hy4 k, hd4 k])
  have hv1 : ∀ k, ENNReal.ofReal m ≤ dlambdaEnergy H (ball 0 1) (v k) := fun k => by
    have h1 := harea k 0 1 (by simpa using hunit k)
    simp only [mul_zero, add_zero, mul_one] at h1
    rw [h1]
    exact (hdy k).2.2.2.1
  have hhalf : ∀ k (a : ℂ), ‖a‖ ≤ 1 → dlambdaEnergy H (ball a (1 / 2)) (v k) < ENNReal.ofReal m := by
    intro k a ha
    have h1 : ‖y k + (d k : ℂ) * a‖ ≤ 1 / 2 := by
      have h2 := norm_add_le (y k) ((d k : ℂ) * a)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 k).le] at h2
      nlinarith [hy4 k, hd4 k, hd0 k, norm_nonneg a]
    rw [harea k a (1 / 2) (ball_subset_ball' (by
      rw [dist_zero_right]; linarith [hd4 k])), mul_one_div]
    exact (hdy k).2.2.2.2.1 _ h1
  have hR1 : ∀ k, 1 < R k := fun k => by
    have := hdR k
    by_contra h
    push_neg at h
    nlinarith [hd4 k, hd0 k, hR0 k]
  have hvfin : ∀ k, ∀ S ⊆ ball (0 : ℂ) (R k), dlambdaEnergy H S (v k) ≠ ⊤ := fun k S hS =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((rl_dlambda_le H hH J hJ _ isOpen_ball (v k) (hvfe k) S hS).trans (hvE k))
  have hvact : ∀ k (ρ : ℝ), 1 ≤ ρ → ρ < R k → m ≤ loopAction H (v k) (ccwLoop ρ) := by
    intro k ρ h1 h2
    have h3 := rl_disk_action H hH J hJ _ isOpen_ball (v k) (hvfe k) 0 ρ (by linarith)
      (closedBall_subset_ball h2)
    simp only [zero_add] at h3
    have h4 : (fun t => ccwLoop ρ t) = ccwLoop ρ := rfl
    rw [h4] at h3
    rw [h3]
    exact (ENNReal.ofReal_le_iff_le_toReal (hvfin k _ (ball_subset_ball h2.le))).1
      ((hv1 k).trans (lintegral_mono_set (ball_subset_ball h1)))
  have hvd : ∀ k, dlambdaEnergy H {w | 1 < ‖w‖ ∧ ‖w‖ < R k} (v k) ≤ ENNReal.ofReal e := by
    intro k
    set A : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < R k} with hAdef
    have hAm : MeasurableSet A := ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hdis : Disjoint (ball (0 : ℂ) 1) A := Set.disjoint_left.2 fun w h1 h2 => by
      have := mem_ball_zero_iff.1 h1
      linarith [h2.1]
    have hsum : dlambdaEnergy H (ball 0 1) (v k) + dlambdaEnergy H A (v k) =
        dlambdaEnergy H (ball 0 1 ∪ A) (v k) := (lintegral_union hAm hdis).symm
    have hsub : ball 0 1 ∪ A ⊆ {w : ℂ | y k + (d k : ℂ) * w ∈ ball (0 : ℂ) (4 / 5)} := by
      intro w hw
      have hwR : ‖w‖ < R k := by
        rcases hw with h | h
        · exact (mem_ball_zero_iff.1 h).trans (hR1 k)
        · exact h.2
      exact mem_ball_zero_iff.2 ((hin k w hwR).trans (by norm_num))
    have h1 : dlambdaEnergy H (ball 0 1 ∪ A) (v k) ≤ ENNReal.ofReal (P.T + e / 2) := by
      refine (lintegral_mono_set hsub).trans ?_
      have h2 := ((hres k).2.2.2 (ball 0 (4 / 5)) (ball_subset_ball (by norm_num))
        measurableSet_ball).2
      exact h2.le.trans (hNk k).2.1.le
    rw [← hsum] at h1
    have h3 : ENNReal.ofReal (P.T + e / 2) = ENNReal.ofReal m + ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add hm0.le he.le]; congr 1; rw [hm]; ring
    rw [h3] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
      ((add_le_add_left (hv1 k) _).trans h1)
  -- the outer loops
  have hvloop : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ k in atTop, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (v k) (ccwLoop (l * R k)) t - P.x (P.T * t + c)‖ ≤ ε := by
    intro l hl ε hε
    have hl2 : l / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
    obtain ⟨c', hc', -⟩ := hFloop (l / 2) hl2.1
    have heq : ∀ k t, loopInS H (v k) (ccwLoop (l * R k)) t =
        proj H (u' k (y k + ccwLoop (l / 2) t)) := by
      intro k t
      simp only [loopInS, hv, ccwLoop]
      congr 3
      have h1 : (d k : ℂ) * ((l * R k : ℝ) : ℂ) = ((l / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        calc d k * (l * R k) = l * (d k * R k) := by ring
          _ = l / 2 := by rw [hdR]; ring
      rw [← mul_assoc, h1]
    by_contra hcon
    have hfr : ∃ᶠ k in atTop, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ε < ‖proj H (u' k (y k + ccwLoop (l / 2) t)) - proj H (trivialCylinder P (ccwLoop (l / 2) t))‖ := by
      refine (not_eventually.1 hcon).mono fun k hk => ?_
      push_neg at hk
      obtain ⟨t, ht⟩ := hk c'
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have h1 : ccwLoop (l / 2) (Int.fract t) = ccwLoop (l / 2) t := by
        have h2 := ((lh_ccw_periodic (l / 2)).int_mul ⌊t⌋) (Int.fract t)
        rw [mul_one, Int.fract_add_floor] at h2
        exact h2.symm
      rw [h1]
      rw [heq, ← hc'] at ht
      exact ht
    obtain ⟨σ, hσ, hσP⟩ := extraction_of_frequently_atTop hfr
    choose t ht htε using hσP
    obtain ⟨t₀, -, τ, hτ, htlim⟩ := isCompact_Icc.tendsto_subseq ht
    have hστ : Tendsto (fun j => σ (τ j)) atTop atTop := hσ.tendsto_atTop.comp hτ.tendsto_atTop
    have hcc : Tendsto (fun j => ccwLoop (l / 2) (t (τ j))) atTop (𝓝 (ccwLoop (l / 2) t₀)) :=
      (lh_ccw_contDiff (l / 2)).continuous.continuousAt.tendsto.comp htlim
    have hw₀ := hcW (l / 2) hl2 t₀
    have hFc : ContinuousAt (trivialCylinder P) (ccwLoop (l / 2) t₀) :=
      hFs.continuousOn.continuousAt (hWo.mem_nhds hw₀)
    have hpc : ContinuousAt (proj H) (trivialCylinder P (ccwLoop (l / 2) t₀)) :=
      hprojs.continuousOn.continuousAt (isOpen_ne.mem_nhds (hF0 _ hw₀))
    have hpt : Tendsto (fun j => y (σ (τ j)) + ccwLoop (l / 2) (t (τ j))) atTop
        (𝓝 (ccwLoop (l / 2) t₀)) := by
      simpa using (hylim.comp hστ).add hcc
    -- locally uniform convergence of the maps
    have hun : TendstoLocallyUniformlyOn (fun j => u' (σ (τ j))) (trivialCylinder P) atTop W := by
      refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).2 fun K hK hKc => ?_
      have h0 := (lh_conv_subseq hconv' hστ) K hK hKc 0
      rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
      intro ε' hε'
      filter_upwards [h0 ε' hε'] with j hj x hx
      have h1 := hj x hx
      rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
        Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
      rwa [dist_eq_norm]
    have hlim1 := hun.tendsto_comp hFc.continuousWithinAt hw₀
      (tendsto_nhdsWithin_iff.2 ⟨hpt, hpt.eventually (hWo.mem_nhds hw₀)⟩)
    have hlim2 := (hpc.tendsto.comp hlim1).sub (hpc.tendsto.comp (hFc.tendsto.comp hcc))
    rw [sub_self] at hlim2
    obtain ⟨j, hj⟩ := (hlim2.norm.eventually (gt_mem_nhds (by simpa using hε))).exists
    exact absurd (htε (τ j)) (not_lt.2 hj.le)
  -- the limit
  obtain ⟨φ, hφ, Γ, c, w, -, hw, -, hwconv, hmass⟩ :=
    exists_subseq_tendstoCInftyLocOn_off_finite_of_ball H hH J hJ C e (P.T_pos.le.trans hPC) he he₁
      R hRlim v hvfe hvE
  have hφt := hφ.tendsto_atTop
  have hΓ : ∀ a ∈ Γ, ‖a‖ ≤ 1 := by
    intro a ha
    by_contra hcon
    push_neg at hcon
    obtain ⟨k, hk1, hk2⟩ := ((hmass a ha (‖a‖ - 1) (by linarith)).and
      ((hRlim.comp hφt).eventually (eventually_gt_atTop (2 * ‖a‖)))).exists
    have hsub : ball a (‖a‖ - 1) ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R (φ k)} := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have h1 := norm_sub_norm_le a x
      have h2 := norm_sub_norm_le x a
      rw [norm_sub_rev] at h1
      have h3 : 2 * ‖a‖ < R (φ k) := hk2
      exact ⟨by linarith, by linarith⟩
    exact absurd (hk1.trans_le ((lintegral_mono_set hsub).trans (hvd (φ k)))) (lt_irrefl _)
  obtain ⟨hend, hactinf⟩ := isNondegenerateEnd_cylInf_of_loops_near H hH J hJ P C e m hPC hnd he he₁
    he₂ hm0 (fun k => R (φ k)) (hRlim.comp hφt) (fun k => v (φ k)) (fun k => hvfe _)
    (fun k => hvE _) (fun k => hvd _) (fun k ρ h1 h2 => hvact _ ρ h1.le h2)
    (fun l hl ε hε => hφt.eventually (hvloop l hl ε hε)) Γ hΓ w hw c hwconv
  have hneg := fun a (ha : a ∈ Γ) => isNondegenerateEnd_cylEndAt_of_dlambdaEnergy_concentrates H hH J
    hJ C hnd (fun k => R (φ k)) (hRlim.comp hφt) (fun k => v (φ k)) (fun k => hvfe _)
    (fun k => hvE _) Γ w hw c hwconv a ha e he (fun ρ hρ => (hmass a ha ρ hρ).mono fun k hk => hk.le)
  refine ⟨fun k => φ k + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, fun k => y (φ k),
    fun k => d (φ k), c, Γ, w, hylim.comp hφt, hdlim.comp hφt, fun k => hd0 _, hwconv, hw, hend, ?_,
    fun a ha => ?_⟩
  swap
  · obtain ⟨Q, hQ, hQe, -⟩ := hneg a ha
    exact ⟨Q, hQ, hQe⟩
  -- positive area
  refine pos_iff_ne_zero.2 fun hzero => ?_
  obtain ⟨z₁, hΓ₁, -, hact₁⟩ := exists_eq_singleton_of_dlambdaEnergy_eq_zero H hH J hJ Γ w hw P hP
    hend hactinf (fun a ha => (hneg a ha).choose_spec.2.2) hzero
  have hz₁ : ‖z₁‖ ≤ 1 := hΓ z₁ (by rw [hΓ₁]; exact Finset.mem_singleton_self _)
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  have hΓm : ∀ x : ℂ, x ≠ z₁ → x ∈ ((↑Γ)ᶜ : Set ℂ) := fun x hx h => hx (by
    rw [hΓ₁] at h; simpa using h)
  -- convergence of the actions
  have hcirc : ∀ (a : ℂ) (ρ : ℝ), 0 < ρ → (∀ t, a + ccwLoop ρ t ≠ z₁) →
      Tendsto (fun k => (dlambdaEnergy H (ball a ρ) (v (φ k))).toReal) atTop
        (𝓝 (loopAction H w (fun t => a + ccwLoop ρ t))) := by
    intro a ρ hρ hne
    set W' : Set ℂ := ((↑Γ)ᶜ : Set ℂ) ∩ ball a (ρ + 1) with hW'
    have hWm : ∀ t, a + ccwLoop ρ t ∈ W' := fun t => ⟨hΓm _ (hne t), by
      simp [mem_ball, dist_eq_norm, lh_ccw_norm ρ t hρ]⟩
    have hWR : ∀ᶠ k in atTop, ball a (ρ + 1) ⊆ ball 0 (R (φ k)) := by
      filter_upwards [(hRlim.comp hφt).eventually (eventually_gt_atTop (ρ + 1 + ‖a‖))] with k hk
      exact ball_subset_ball' (by rw [dist_zero_right]; exact le_of_lt hk)
    have h1 := (rl_loops_ev H hH J hJ (fun t => a + ccwLoop ρ t) (rl_circle_contDiff a ρ)
      (rl_circle_periodic a ρ) W' (hUo.inter isOpen_ball) hWm (fun k => shiftA (c k) (v (φ k))) w
      (by
        filter_upwards [hWR] with k hk
        exact ⟨(contDiff_const_smul (Real.exp (2 * c k))).comp_contDiffOn
          ((hvfe _).1.mono (Set.inter_subset_right.trans hk)),
          fun x hx => smul_ne_zero (Real.exp_pos _).ne' ((hvfe _).2.1 x (hk hx.2))⟩)
      (hw.1.mono Set.inter_subset_left) (fun x hx => hw.2.1 x hx.1)
      (lh_conv_mono Set.inter_subset_left hwconv)).1
    refine h1.congr' ?_
    filter_upwards [hWR] with k hk
    rw [← rl_disk_action H hH J hJ _ isOpen_ball (v (φ k)) (hvfe _) a ρ hρ
      ((closedBall_subset_ball (by linarith)).trans hk)]
    exact lh_loopAction_smul H hH (v (φ k)) _ (Real.exp_pos _) _
      (fun t => (hvfe _).2.1 _ (hk (hWm t).2))
  have hcn : ∀ (ρ : ℝ), 0 < ρ → ∀ t, z₁ + ccwLoop ρ t ≠ z₁ := fun ρ hρ t h => by
    have h1 : ccwLoop ρ t = 0 := by simpa using h
    have h2 := lh_ccw_norm ρ t hρ
    rw [h1, norm_zero] at h2
    exact hρ.ne h2
  have h2 := hcirc 0 2 two_pos (fun t h => by
    rw [zero_add] at h
    have := lh_ccw_norm 2 t two_pos
    rw [h] at this
    linarith)
  have h2' : loopAction H w (fun t => 0 + ccwLoop 2 t) = P.T := by
    simp only [zero_add]
    exact hact₁ 2 (by linarith)
  rw [h2'] at h2
  have h4 := hcirc z₁ 4 (by norm_num) (hcn 4 (by norm_num))
  have h12 := hcirc z₁ (1 / 2) (by norm_num) (hcn _ (by norm_num))
  have hT4 : P.T ≤ loopAction H w (fun t => z₁ + ccwLoop 4 t) := by
    refine le_of_tendsto_of_tendsto h2 h4 ?_
    filter_upwards [(hRlim.comp hφt).eventually (eventually_gt_atTop 5)] with k hk
    refine ENNReal.toReal_mono (hvfin _ _ (ball_subset_ball' ?_)) (lintegral_mono_set
      (ball_subset_ball' ?_))
    · rw [dist_zero_right]
      have : (5 : ℝ) < R (φ k) := hk
      linarith
    · rw [dist_zero_left]; linarith
  have hT12 : P.T ≤ loopAction H w (fun t => z₁ + ccwLoop (1 / 2) t) :=
    hT4.trans (rm_annulus H hH J hJ _ hUo w hw hzero z₁ (1 / 2) 4 (by norm_num) (by norm_num)
      (fun x hx => hΓm x (fun h => by rw [h, sub_self, norm_zero] at hx; norm_num at hx)))
  obtain ⟨k, hk⟩ := (h12.eventually (lt_mem_nhds (show m < _ by linarith))).exists
  have h5 := hhalf (φ k) z₁ hz₁
  exact absurd ((ENNReal.lt_ofReal_iff_toReal_lt h5.ne_top).1 h5) (not_lt.2 hk.le)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsFiniteEnergyCurve H J (ball 0 1) (u n))
    (hE : ∀ n, energy H (ball 0 1) (u n) ≤ ENNReal.ofReal C)
    (hconv : JHolomorphic.TendstoCInftyLocOn u (trivialCylinder P) (ball 0 1 \ {0})) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1),
      Tendsto z atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < δ n) ∧
      JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
        (Γ : Set ℂ)ᶜ ∧
      IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v ∧ IsNondegenerateEnd H v cylInf P 1 ∧
      0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v ∧
      ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1) :=
  FiniteEnergyPlane.exists_rescaled_limit_of_tendsto_trivialCylinder_aux H hH J hJ P hP C hnd u hu hE hconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2012), Lemma 5.7; Hryniewicz (2014), § 3.2 (34) and Lemma 3.8. Let `P` be prime, and suppose every
periodic orbit of period at most `C` is nondegenerate. Let `u_n` be `J̃`-holomorphic maps on the open unit disk of
Hofer energy at most `C`, converging in `C^∞_loc` on the punctured disk to the trivial cylinder over `P`. After
passing to a subsequence there are `z_n → 0`, `δ_n → 0`, `δ_n > 0`, and `c_n ∈ ℝ` such that
`(c_n · u_n)(z_n + δ_n z)` converges in `C^∞_loc` on `ℂ \ Γ`, for a finite set `Γ`, to a finite-energy curve `v`
that is asymptotic to `P` at `∞`, has `∫ v*dλ > 0`, and whose punctures in `Γ` are negative and asymptotic
to orbits of period at most `C`. -/
theorem exists_rescaled_limit_of_tendsto_trivialCylinder (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsFiniteEnergyCurve H J (ball 0 1) (u n))
    (hE : ∀ n, energy H (ball 0 1) (u n) ≤ ENNReal.ofReal C)
    (hconv : JHolomorphic.TendstoCInftyLocOn u (trivialCylinder P) (ball 0 1 \ {0})) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1),
      Tendsto z atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < δ n) ∧
      JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
        (Γ : Set ℂ)ᶜ ∧
      IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v ∧ IsNondegenerateEnd H v cylInf P 1 ∧
      0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v ∧
      ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1) := by
  first
  | exact _root_.solution H hH J hJ P hP C hnd u hu hE hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
