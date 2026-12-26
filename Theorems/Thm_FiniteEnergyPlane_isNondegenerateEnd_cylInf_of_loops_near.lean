import Definitions.Def_FiniteEnergyPlane_Fredholm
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
import Theorems.Thm_FiniteEnergyPlane_isAsymptoticallyCylindricalEnd_of_isNondegenerate
import Theorems.Thm_FiniteEnergyPlane_hasExpAsymptoticsEnd_of_isAsymptoticallyCylindricalEnd
import Theorems.Thm_FiniteEnergyPlane_loopAction_cwLoop_eq_neg_ccwLoop
import Theorems.Thm_FiniteEnergyPlane_energyDensity_nonneg
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_families_finite
import Theorems.Thm_FiniteEnergyPlane_loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset
import Theorems.Thm_FiniteEnergyPlane_exists_loop_near_reebOrbit_of_small_area_annulus
import Theorems.Thm_FiniteEnergyPlane_punctured_disk_asymptotics
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_comp_inv_exterior
import Theorems.Thm_FiniteEnergyPlane_exists_phase_eq_of_forall_close_shift
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_tendsto_loopAction_of_isRemovablePuncture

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

private theorem la_inv_cylEnd (s t : ℝ) : (cylEnd s t)⁻¹ = cylInf s t := by
  unfold cylEnd cylInf cwLoop ccwLoop
  rw [zero_add, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg,
    neg_mul, neg_neg]

private theorem la_inv_cwLoop (R : ℝ) (hR : 0 < R) (t : ℝ) : (cwLoop 0 R⁻¹ t)⁻¹ = ccwLoop R t := by
  unfold cwLoop ccwLoop
  rw [zero_add, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv, inv_inv, neg_mul, neg_neg]

private theorem la_eventually_le (C b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, C * Real.exp (-(b * s)) ≤ ε := by
  have h : Tendsto (fun s : ℝ => C * Real.exp (-(b * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(b * s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hε))
  exact ⟨s₀, hs₀⟩

private theorem la_isNondegenerateEnd_of_hasExp {n : ℕ} (H : V n → ℝ) (u : ℂ → V n)
    (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε b : ℝ) (hb : 0 < b)
    (h : HasExpAsymptoticsEnd H u e P ε b) : IsNondegenerateEnd H u e P ε := by
  obtain ⟨d, c, ⟨-, ha⟩, ⟨-, hw⟩⟩ := h
  obtain ⟨Ca, sa, hCa⟩ := ha 0
  obtain ⟨Cw, sw, hCw⟩ := hw 0
  refine ⟨d, c, b / 2, by positivity, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨s₀, hs₀⟩ := la_eventually_le Ca b δ hb hδ
    refine ⟨max s₀ sa, fun s hs t => ?_⟩
    have := hCa s (le_trans (le_max_right _ _) hs) t
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (hs₀ s (le_trans (le_max_left _ _) hs))
  · intro δ hδ
    obtain ⟨s₀, hs₀⟩ := la_eventually_le Cw (b / 2) δ (by positivity) hδ
    refine ⟨max s₀ sw, fun s hs t => ?_⟩
    have := hCw s (le_trans (le_max_right _ _) hs) t
    rw [norm_iteratedFDeriv_zero] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (b / 2 * s) * ‖endW H u e (s, t) - P.x (ε * P.T * t + c)‖
        ≤ Real.exp (b / 2 * s) * (Cw * Real.exp (-(b * s))) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Cw * Real.exp (-(b / 2 * s)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ δ := hs₀ s (le_trans (le_max_left _ _) hs)

/-- A loop limit over a nondegenerate orbit gives a nondegenerate end. -/
private theorem la_isNondegenerateEnd_of_loops {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0))
    (c : ℝ) (hconv : TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ k)))
      (fun t => P.x (σ * P.T * t + c))) :
    IsNondegenerateEnd H u cylEnd P σ := by
  have hac := isAsymptoticallyCylindricalEnd_of_isNondegenerate H hH J hJ u hu P hP σ hσ ρ hρ hρ0 c
    hconv
  obtain ⟨b, hb, hexp⟩ := hasExpAsymptoticsEnd_of_isAsymptoticallyCylindricalEnd H hH J hJ u hu P hP
    σ hσ hac
  exact la_isNondegenerateEnd_of_hasExp H u cylEnd P σ b hb hexp

/-- `ρ₀ • ` periodic loops: uniform convergence on `[0, 1]` is uniform on `ℝ`. -/
private theorem la_loop_periodic {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (z₀ : ℂ) (ρ : ℝ) :
    Function.Periodic (loopInS H u (fun t => z₀ + ccwLoop ρ t)) 1 := by
  intro t
  simp only [loopInS, lh_ccw_periodic ρ t]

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
open scoped ContDiff ENNReal Real

/-- A function on an interval that is locally constant is constant. -/
private theorem re_constant {α : Type*} (a b : ℝ) (idx : ℝ → α)
    (hloc : ∀ ρ ∈ Set.Icc a b, ∃ r > 0, ∀ ρ' ∈ Set.Icc a b, |ρ' - ρ| < r → idx ρ' = idx ρ)
    (ρ ρ' : ℝ) (hρ : ρ ∈ Set.Icc a b) (hρ' : ρ' ∈ Set.Icc a b) : idx ρ = idx ρ' := by
  haveI : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hlc : IsLocallyConstant (fun x : Set.Icc a b => idx x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨r, hr, h⟩ := hloc x x.2
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact h y y.2 (by rwa [mem_ball, Subtype.dist_eq, Real.dist_eq] at hy)
  exact hlc.apply_eq_of_preconnectedSpace ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩

/-- Loops of curves on growing disks with small area outside the unit disk stay near `P` on the whole
neck, if they are near `P` at the outer radii. -/
private theorem re_neck {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (C e η : ℝ) (hPC : P.T ≤ C) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) (he : 0 < e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (he₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T|)
    (hη : 0 < η) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (u k))
    (hE : ∀ k, energy H (ball 0 (R k)) (u k) ≤ ENNReal.ofReal C)
    (hd : ∀ k, dlambdaEnergy H {z | 1 < ‖z‖ ∧ ‖z‖ < R k} (u k) ≤ ENNReal.ofReal e)
    (hact : ∀ k, ∀ ρ : ℝ, 1 < ρ → ρ < R k → η ≤ loopAction H (u k) (ccwLoop ρ))
    (hloop : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ k in atTop, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (u k) (ccwLoop (l * R k)) t - P.x (P.T * t + c)‖ ≤ ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ l : ℝ, 0 < ρ₀ ∧ 0 < l ∧ ∀ᶠ k in atTop, ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ l * R k →
      ∃ c : ℝ, ∀ t : ℝ, ‖loopInS H (u k) (ccwLoop ρ) t - P.x (P.T * t + c)‖ ≤ ε := by
  classical
  obtain ⟨N, Q, δ, hδ, hQT, hQall, hgap⟩ := exists_reebOrbit_families_finite H hH C hnd
  obtain ⟨i₀, hi₀, c₀, hc₀⟩ := hQall P hPC
  haveI : Nonempty (Fin N) := ⟨i₀⟩
  set ε' : ℝ := min ε (δ / 4) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨h, hh, hnear⟩ := exists_loop_near_reebOrbit_of_small_area_annulus H hH J hJ C e η he
    he₁ he₂ hη 0 ε' hε'pos
  have hEpos := Real.exp_pos (2 * π * h)
  have hE1 : 1 < Real.exp (2 * π * h) := Real.one_lt_exp_iff.2 (by positivity)
  set l : ℝ := (Real.exp (2 * π * h))⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 hEpos
  have hl1 : l < 1 := inv_lt_one_of_one_lt₀ hE1
  refine ⟨Real.exp (2 * π * h), l, hEpos, hl0, ?_⟩
  set ρ₀ : ℝ := Real.exp (2 * π * h) with hρ₀
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  filter_upwards [hloop l ⟨hl0, hl1⟩ (δ / 4) (by positivity),
    hR.eventually (eventually_gt_atTop 0)] with k hk hRk ρ hρ hρl
  set ρ₂ : ℝ := l * R k with hρ₂
  have hρ₂R : ρ₂ < R k := by nlinarith
  have hfam : ∀ ρ : ℝ, ρ ∈ Set.Icc ρ₀ ρ₂ → ∃ i : Fin N, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (u k) (ccwLoop ρ) t - (Q i).x ((Q i).T * t + c)‖ ≤ ε' := by
    intro ρ hρ
    have hsub : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < R k} ⊆ ball 0 (R k) := fun z hz =>
      mem_ball_zero_iff.2 hz.2
    obtain ⟨Q', hQ', c, hc⟩ := hnear 1 (R k) (u k) one_pos (lh_fe_mono H J hsub _ (hu k))
      ((iSup₂_mono fun _ _ => lintegral_mono_set hsub).trans (hE k)) (hd k) (hact k) ρ
      (by rw [one_mul]; exact hρ.1)
      (by
        have h1 := mul_le_mul_of_nonneg_right hρ.2 hEpos.le
        have h2 : l * R k * ρ₀ = R k := by
          rw [mul_right_comm, hl, inv_mul_cancel₀ hEpos.ne', one_mul]
        rwa [hρ₂, h2] at h1)
    obtain ⟨i, hi, c', hc'⟩ := hQall Q' hQ'
    refine ⟨i, c + c', fun t => ?_⟩
    have := hc 0 le_rfl t
    simp only [iteratedDeriv_zero] at this
    rw [hc', ← hi, add_assoc] at this
    exact this
  choose! idx cidx hidx using hfam
  have hloopc : ContinuousOn (fun p : ℝ × ℝ => proj H (u k (ccwLoop p.1 p.2)))
      (Set.Icc ρ₀ ρ₂ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun z => proj H (u k z)) (ball 0 (R k)) :=
      hprojs.comp (hu k).1 (fun z hz => (hu k).2.1 z hz)
    refine h1.continuousOn.comp (f := fun p : ℝ × ℝ => ccwLoop p.1 p.2) ?_ ?_
    · simp only [ccwLoop]
      fun_prop
    · intro p hp
      rw [mem_ball_zero_iff, lh_ccw_norm _ _ (hEpos.trans_le hp.1.1)]
      exact hp.1.2.trans_lt hρ₂R
  have hle : ε' ≤ δ / 4 := min_le_right _ _
  have hdiff : ∀ ρ ρ' : ℝ, ρ ∈ Set.Icc ρ₀ ρ₂ → ρ' ∈ Set.Icc ρ₀ ρ₂ → idx ρ ≠ idx ρ' →
      ∃ t : ℝ, δ / 2 ≤ ‖loopInS H (u k) (ccwLoop ρ) t - loopInS H (u k) (ccwLoop ρ') t‖ := by
    intro ρ ρ' hρ hρ' hij
    obtain ⟨t, ht⟩ := hgap _ _ hij (cidx ρ) (cidx ρ')
    refine ⟨t, ?_⟩
    have h1 := hidx ρ hρ t
    have h2 := hidx ρ' hρ' t
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((Q (idx ρ)).x ((Q (idx ρ)).T * t + cidx ρ))
      (loopInS H (u k) (ccwLoop ρ) t) ((Q (idx ρ')).x ((Q (idx ρ')).T * t + cidx ρ'))
    have h4 := norm_sub_le_norm_sub_add_norm_sub (loopInS H (u k) (ccwLoop ρ) t)
      (loopInS H (u k) (ccwLoop ρ') t) ((Q (idx ρ')).x ((Q (idx ρ')).T * t + cidx ρ'))
    rw [norm_sub_rev] at h1
    linarith
  have hlocal : ∀ ρ ∈ Set.Icc ρ₀ ρ₂, ∃ r > 0, ∀ ρ' ∈ Set.Icc ρ₀ ρ₂, |ρ' - ρ| < r →
      idx ρ' = idx ρ := by
    intro ρ hρ
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hloopc
    obtain ⟨r, hr, hrr⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / 2) (by positivity)
    refine ⟨r, hr, fun ρ' hρ' hlt => ?_⟩
    by_contra hne
    obtain ⟨t, ht⟩ := hdiff ρ' ρ hρ' hρ hne
    obtain ⟨t', ht', hett⟩ : ∃ t' ∈ Set.Icc (0 : ℝ) 1, ∀ R : ℝ, ccwLoop R t = ccwLoop R t' := by
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun R => ?_⟩
      have e := ((lh_ccw_periodic R).int_mul ⌊t⌋) (Int.fract t)
      rw [show Int.fract t + (⌊t⌋ : ℝ) * 1 = t by rw [mul_one]; exact Int.fract_add_floor t] at e
      exact e
    simp only [loopInS, hett] at ht
    have hd := hrr (ρ', t') ⟨hρ', ht'⟩ (ρ, t') ⟨hρ, ht'⟩ (by
      rw [Prod.dist_eq]
      simp only [dist_self]
      rw [Real.dist_eq, max_eq_left (abs_nonneg _)]
      exact hlt)
    rw [dist_eq_norm] at hd
    simp only at hd
    linarith
  have hρm : ρ ∈ Set.Icc ρ₀ ρ₂ := ⟨hρ, hρl⟩
  have hρ₂m : ρ₂ ∈ Set.Icc ρ₀ ρ₂ := ⟨hρ.trans hρl, le_rfl⟩
  have hidx₀ : idx ρ₂ = i₀ := by
    by_contra hne
    obtain ⟨c₁, hc₁⟩ := hk
    obtain ⟨t, ht⟩ := hgap (idx ρ₂) i₀ hne (cidx ρ₂) (c₁ + c₀)
    have h1 := hidx ρ₂ hρ₂m t
    have h4 := hc₁ t
    rw [hc₀, ← hi₀, add_assoc] at h4
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((Q (idx ρ₂)).x ((Q (idx ρ₂)).T * t + cidx ρ₂))
      (loopInS H (u k) (ccwLoop ρ₂) t) ((Q i₀).x ((Q i₀).T * t + (c₁ + c₀)))
    rw [norm_sub_rev] at h1
    linarith
  have hidxρ : idx ρ = i₀ := by rw [← hidx₀]; exact re_constant ρ₀ ρ₂ idx hlocal ρ ρ₂ hρm hρ₂m
  refine ⟨cidx ρ - c₀, fun t => ?_⟩
  have h1 := hidx ρ hρm t
  rw [hidxρ] at h1
  have e : P.x (P.T * t + (cidx ρ - c₀)) = (Q i₀).x ((Q i₀).T * t + cidx ρ) := by
    rw [hc₀, hi₀]
    congr 1
    ring
  rw [e]
  exact h1.trans (min_le_left _ _)

private theorem isNondegenerateEnd_cylInf_of_loops_near_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (C e η : ℝ) (hPC : P.T ≤ C) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) (he : 0 < e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (he₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T|)
    (hη : 0 < η) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (u k))
    (hE : ∀ k, energy H (ball 0 (R k)) (u k) ≤ ENNReal.ofReal C)
    (hd : ∀ k, dlambdaEnergy H {z | 1 < ‖z‖ ∧ ‖z‖ < R k} (u k) ≤ ENNReal.ofReal e)
    (hact : ∀ k, ∀ ρ : ℝ, 1 < ρ → ρ < R k → η ≤ loopAction H (u k) (ccwLoop ρ))
    (hloop : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ k in atTop, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (u k) (ccwLoop (l * R k)) t - P.x (P.T * t + c)‖ ≤ ε)
    (Γ : Finset ℂ) (hΓ : ∀ z ∈ Γ, ‖z‖ ≤ 1) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ)
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (u k)) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 ∧
      Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 P.T) := by
  classical
  have hC : 0 < C := P.T_pos.trans_le hPC
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  have hmem : ∀ ρ : ℝ, 1 < ρ → ∀ t, ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ) := fun ρ hρ t ht => by
    have h1 := hΓ _ (Finset.mem_coe.1 ht)
    rw [lh_ccw_norm ρ t (by linarith)] at h1
    linarith
  -- convergence of the circles
  have hcirc : ∀ ρ : ℝ, 1 < ρ → Tendsto (fun k => loopAction H (u k) (ccwLoop ρ)) atTop
      (𝓝 (loopAction H w (ccwLoop ρ))) ∧ ∀ ε > 0, ∀ᶠ k in atTop, ∀ t,
        ‖loopInS H (u k) (ccwLoop ρ) t - loopInS H w (ccwLoop ρ) t‖ < ε := by
    intro ρ hρ
    set W : Set ℂ := ((↑Γ)ᶜ : Set ℂ) ∩ ball 0 (ρ + 1) with hW
    have hWm : ∀ t, ccwLoop ρ t ∈ W := fun t => ⟨hmem ρ hρ t, by
      rw [mem_ball_zero_iff, lh_ccw_norm ρ t (by linarith)]; linarith⟩
    have hWR : ∀ᶠ k in atTop, W ⊆ ball 0 (R k) := by
      filter_upwards [hR.eventually (eventually_gt_atTop (ρ + 1))] with k hk
      exact Set.inter_subset_right.trans (ball_subset_ball hk.le)
    obtain ⟨h1, h2⟩ := rl_loops_ev H hH J hJ (ccwLoop ρ) (lh_ccw_contDiff ρ)
      (lh_ccw_periodic ρ) W (hUo.inter isOpen_ball) hWm (fun k => shiftA (c k) (u k)) w
      (by
        filter_upwards [hWR] with k hk
        exact ⟨(contDiff_const_smul (Real.exp (2 * c k))).comp_contDiffOn ((hu k).1.mono hk),
          fun z hz => smul_ne_zero (Real.exp_pos _).ne' ((hu k).2.1 z (hk hz))⟩)
      (hw.1.mono Set.inter_subset_left) (fun z hz => hw.2.1 z hz.1)
      (lh_conv_mono Set.inter_subset_left hconv)
    constructor
    · refine h1.congr' ?_
      filter_upwards [hWR] with k hk
      exact lh_loopAction_smul H hH (u k) _ (Real.exp_pos _) _ (fun t => (hu k).2.1 _ (hk (hWm t)))
    · intro ε hε
      filter_upwards [hWR, h2 ε hε] with k hk h3 t
      have h4 : loopInS H (shiftA (c k) (u k)) (ccwLoop ρ) = loopInS H (u k) (ccwLoop ρ) :=
        lh_loopInS_smul H hH (u k) _ (Real.exp_pos _) _ (fun t => (hu k).2.1 _ (hk (hWm t)))
      rw [← h4]; exact h3 t
  have hactw : ∀ ρ : ℝ, 1 < ρ → η ≤ loopAction H w (ccwLoop ρ) ∧
      loopAction H w (ccwLoop ρ) ≤ C := fun ρ hρ => by
    have hev := hR.eventually (eventually_gt_atTop ρ)
    refine ⟨ge_of_tendsto (hcirc ρ hρ).1 (hev.mono fun k hk => hact k ρ hρ hk),
      le_of_tendsto (hcirc ρ hρ).1 (hev.mono fun k hk => ?_)⟩
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 (R k) := closedBall_subset_ball hk
    have h1 := rl_disk_action H hH J hJ _ isOpen_ball (u k) (hu k) 0 ρ (by linarith) hsub
    simp only [zero_add] at h1
    have h2 : (fun t => ccwLoop ρ t) = ccwLoop ρ := rfl
    rw [h2] at h1
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal hC.le ((rl_dlambda_le H hH J hJ _ isOpen_ball (u k) (hu k) _
      (ball_subset_closedBall.trans hsub)).trans (hE k))
  -- inversion
  have hsubext : {z : ℂ | 1 < ‖z‖} ⊆ ((↑Γ)ᶜ : Set ℂ) := fun z hz hzΓ => by
    have h1 := hΓ z (Finset.mem_coe.1 hzΓ)
    have h2 : 1 < ‖z‖ := hz
    linarith
  have hwext : IsFiniteEnergyCurve H J {z | 1 < ‖z‖} w := lh_fe_mono H J hsubext w hw
  obtain ⟨hwi, -⟩ := isFiniteEnergyCurve_comp_inv_exterior H hH J hJ 1 1 one_pos (by norm_num) w hwext
  set wi : ℂ → V n := fun z => w z⁻¹ with hwidef
  have hloopinv : ∀ R : ℝ, 0 < R → loopInS H wi (cwLoop 0 R⁻¹) = loopInS H w (ccwLoop R) := by
    intro R hR
    funext t
    simp only [loopInS, hwidef, la_inv_cwLoop R hR]
  have hactinv : ∀ ρ : ℝ, 0 < ρ → loopAction H wi (cwLoop 0 ρ) = loopAction H w (ccwLoop ρ⁻¹) := by
    intro ρ hρ
    simp only [loopAction]
    rw [← hloopinv ρ⁻¹ (inv_pos.2 hρ), inv_inv]
  have hev01 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ 1 < ρ⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ρ hρ
    exact ⟨hρ.1, (one_lt_inv₀ hρ.1).2 hρ.2⟩
  have hge : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), η ≤ loopAction H wi (cwLoop 0 ρ) ∧
      loopAction H wi (cwLoop 0 ρ) ≤ C := by
    filter_upwards [hev01] with ρ hρ
    rw [hactinv ρ hρ.1]
    exact hactw _ hρ.2
  rcases punctured_disk_asymptotics H hH J hJ wi hwi with hrem | ⟨Q₀, -, hQ₀, -, -, hseq⟩
  · exfalso
    have h0 := tendsto_loopAction_of_isRemovablePuncture H hH J hJ wi hrem
    have := ge_of_tendsto h0 (hge.mono fun _ h => h.1)
    linarith
  have hQ₀ge : η ≤ Q₀ := ge_of_tendsto hQ₀ (hge.mono fun _ h => h.1)
  have hQ₀le : Q₀ ≤ C := le_of_tendsto hQ₀ (hge.mono fun _ h => h.2)
  have hQ₀pos : 0 < Q₀ := by linarith
  -- the radii
  set ρs : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹ with hρs
  have hρspos : ∀ k, 0 < ρs k := fun k => inv_pos.2 (by positivity)
  have hρslim : Tendsto ρs atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨φ, hφ, P₁, hP₁T, c₁, hc₁⟩ := hseq ρs hρspos hρslim
  have hφt := hφ.tendsto_atTop
  have hP₁T' : P₁.T = Q₀ := by rw [hP₁T, abs_of_pos hQ₀pos]
  have hP₁nd : P₁.IsNondegenerate := hnd P₁ (by linarith)
  have hρ' : ∀ k, 0 < ρs (φ k) := fun k => hρspos _
  have hρ'0 : Tendsto (fun k => ρs (φ k)) atTop (𝓝 0) := hρslim.comp hφt
  have hend₁ : IsNondegenerateEnd H wi cylEnd P₁ 1 := by
    refine la_isNondegenerateEnd_of_loops H hH J hJ wi hwi P₁ hP₁nd 1 (Or.inl rfl) _ hρ' hρ'0 c₁ ?_
    simpa only [one_mul, hP₁T'] using hc₁
  have hendAeq : endA H wi cylEnd = endA H w cylInf := by
    funext p; simp only [endA, hwidef, la_inv_cylEnd]
  have hendWeq : endW H wi cylEnd = endW H w cylInf := by
    funext p; simp only [endW, hwidef, la_inv_cylEnd]
  -- the loop limit is a loop of `P`
  set Rr : ℕ → ℝ := fun j => (ρs (φ j))⁻¹ with hRr
  have hRlim : Tendsto Rr atTop atTop := by
    have h1 : Tendsto (fun j => (φ j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφt)
    simpa only [hRr, hρs, inv_inv] using h1
  have hloopR : ∀ j, loopInS H wi (cwLoop 0 (ρs (φ j))) = loopInS H w (ccwLoop (Rr j)) := by
    intro j
    rw [← hloopinv (Rr j) (inv_pos.2 (hρ' j))]
    simp only [hRr, inv_inv]
  have hf : ∀ t, Tendsto (fun j => loopInS H w (ccwLoop (Rr j)) t) atTop (𝓝 (P₁.x (Q₀ * t + c₁))) := by
    intro t
    have := (hc₁ 0).tendsto_at t
    simp only [iteratedDeriv_zero] at this
    simpa only [hloopR] using this
  have hclose : ∀ ε > 0, ∀ᶠ j in atTop, ∃ c' : ℝ, ∀ t : ℝ,
      ‖loopInS H w (ccwLoop (Rr j)) t - P.x (P.T * t + c')‖ ≤ ε := by
    intro ε hε
    obtain ⟨ρ₀, l, -, hl, hnear⟩ := re_neck H hH J hJ P C e η hPC hnd he he₁ he₂ hη R hR u hu hE hd
      hact hloop (ε / 2) (half_pos hε)
    filter_upwards [hRlim.eventually (eventually_gt_atTop (max ρ₀ 1))] with j hj
    have hR1 : 1 < Rr j := lt_of_le_of_lt (le_max_right _ _) hj
    have hRρ : ρ₀ ≤ Rr j := (le_max_left _ _).trans hj.le
    obtain ⟨k, hk1, hk2, hk3⟩ := (hnear.and (((hcirc _ hR1).2 (ε / 2) (half_pos hε)).and
      ((hR.const_mul_atTop hl).eventually (eventually_ge_atTop (Rr j))))).exists
    obtain ⟨c', hc'⟩ := hk1 (Rr j) hRρ hk3
    refine ⟨c', fun t => ?_⟩
    have h1 := hk2 t
    have h2 := hc' t
    have h3 := norm_sub_le_norm_sub_add_norm_sub (loopInS H w (ccwLoop (Rr j)) t)
      (loopInS H (u k) (ccwLoop (Rr j)) t) (P.x (P.T * t + c'))
    rw [norm_sub_rev] at h1
    linarith
  have hPc : Continuous P.x := (ReebOrbit.contDiff_x H hH P).continuous
  obtain ⟨c₂, hc₂⟩ := exists_phase_eq_of_forall_close_shift P.T_pos hPc (fun τ => P.periodic τ) P.T
    (fun j => loopInS H w (ccwLoop (Rr j))) (fun t => P₁.x (Q₀ * t + c₁)) hf hclose
  -- equality of the periods
  have hQT : Q₀ = P.T := by
    have hP₁c : ∀ τ, HasDerivAt P₁.x (reeb H (P₁.x τ)) τ := P₁.hasDerivAt
    have hd1 : HasDerivAt (fun t : ℝ => P₁.x (Q₀ * t + c₁)) (Q₀ • reeb H (P₁.x (Q₀ * 0 + c₁))) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Q₀ * t + c₁) Q₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Q₀).add_const c₁
      exact (P₁.hasDerivAt _).scomp 0 h1
    have hd2 : HasDerivAt (fun t : ℝ => P.x (P.T * t + c₂)) (P.T • reeb H (P.x (P.T * 0 + c₂))) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => P.T * t + c₂) P.T 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul P.T).add_const c₂
      exact (P.hasDerivAt _).scomp 0 h1
    have heq : (fun t : ℝ => P₁.x (Q₀ * t + c₁)) = fun t => P.x (P.T * t + c₂) := funext hc₂
    rw [heq] at hd1
    have hv := hd1.unique hd2
    have hpt := hc₂ 0
    rw [hpt] at hv
    have hsp := (reeb_spec H hH _ (P.mem (P.T * 0 + c₂))).2.1
    have hR0 : reeb H (P.x (P.T * 0 + c₂)) ≠ 0 := by
      intro h0
      rw [h0] at hsp
      simp [liouville, omega0, dot] at hsp
    exact smul_left_injective ℝ hR0 hv
  have hP₁TT : P₁.T = P.T := hP₁T'.trans hQT
  refine ⟨?_, ?_⟩
  · obtain ⟨d, c₃, b, hb, h1, h2⟩ := hend₁
    refine ⟨d, c₃ - c₁ + c₂, b, hb, ?_, ?_⟩
    · simpa only [hendAeq, hP₁TT] using h1
    · intro ε hε
      obtain ⟨s₀, hs₀⟩ := h2 ε hε
      refine ⟨s₀, fun s hs t => ?_⟩
      have h3 := hs₀ s hs t
      simp only [hendWeq] at h3 ⊢
      have e : P₁.x (1 * P₁.T * t + c₃) = P.x (1 * P.T * t + (c₃ - c₁ + c₂)) := by
        have := hc₂ (t + (c₃ - c₁) / P.T)
        rw [hQT] at this
        rw [hP₁TT, one_mul, show P.T * t + c₃ = P.T * (t + (c₃ - c₁) / P.T) + c₁ by
          field_simp [P.T_pos.ne']; ring, this]
        congr 1
        field_simp [P.T_pos.ne']
        ring
      rw [e] at h3
      exact h3
  · rw [← hQT]
    have hinv : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
    have := hQ₀.comp hinv
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    simp only [Function.comp_def]
    rw [hactinv _ (inv_pos.2 hρ), inv_inv]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (C e η : ℝ) (hPC : P.T ≤ C) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) (he : 0 < e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (he₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T|)
    (hη : 0 < η) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (u k))
    (hE : ∀ k, energy H (ball 0 (R k)) (u k) ≤ ENNReal.ofReal C)
    (hd : ∀ k, dlambdaEnergy H {z | 1 < ‖z‖ ∧ ‖z‖ < R k} (u k) ≤ ENNReal.ofReal e)
    (hact : ∀ k, ∀ ρ : ℝ, 1 < ρ → ρ < R k → η ≤ loopAction H (u k) (ccwLoop ρ))
    (hloop : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ k in atTop, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (u k) (ccwLoop (l * R k)) t - P.x (P.T * t + c)‖ ≤ ε)
    (Γ : Finset ℂ) (hΓ : ∀ z ∈ Γ, ‖z‖ ≤ 1) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ)
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (u k)) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 ∧
      Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 P.T) :=
  FiniteEnergyPlane.isNondegenerateEnd_cylInf_of_loops_near_aux H hH J hJ P C e η hPC hnd he he₁ he₂ hη R hR u hu hE hd hact hloop Γ hΓ w hw c hconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The end at infinity of a limit of curves on growing disks. Let every periodic Reeb orbit of period at most `C`
be nondegenerate, let `P` be one of them, and let `e > 0` be smaller than each such period and than each difference
of two distinct such periods. Let `u_k` be finite-energy `J̃`-holomorphic curves on `{|z| < R_k}`, `R_k → ∞`, with
Hofer energy at most `C`, `dλ`-energy at most `e` on `{1 < |z| < R_k}`, and action at least `η > 0` on every circle
`|z| = ρ`, `1 < ρ < R_k`. Suppose that for every `l ∈ (0, 1)` the loops of `proj ∘ u_k` on `|z| = l R_k` become
uniformly close to `t ↦ P.x(P.T t + c)`, with phases `c` that may depend on `k`. If `c_k · u_k` converge in
`C^∞_loc(ℂ \ Γ)`, `Γ` a finite subset of the closed unit disk, to a finite-energy curve `w` on `ℂ \ Γ`, then `w` has
a nondegenerate positive puncture at `∞` over `P`, and its actions on `|z| = ρ` tend to `P.T` as `ρ → ∞`. -/
theorem isNondegenerateEnd_cylInf_of_loops_near {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (C e η : ℝ) (hPC : P.T ≤ C) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) (he : 0 < e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (he₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T|)
    (hη : 0 < η) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (u k))
    (hE : ∀ k, energy H (ball 0 (R k)) (u k) ≤ ENNReal.ofReal C)
    (hd : ∀ k, dlambdaEnergy H {z | 1 < ‖z‖ ∧ ‖z‖ < R k} (u k) ≤ ENNReal.ofReal e)
    (hact : ∀ k, ∀ ρ : ℝ, 1 < ρ → ρ < R k → η ≤ loopAction H (u k) (ccwLoop ρ))
    (hloop : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ k in atTop, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (u k) (ccwLoop (l * R k)) t - P.x (P.T * t + c)‖ ≤ ε)
    (Γ : Finset ℂ) (hΓ : ∀ z ∈ Γ, ‖z‖ ≤ 1) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ)
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (u k)) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 ∧
      Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 P.T) := by
  first
  | exact _root_.solution H hH J hJ P C e η hPC hnd he he₁ he₂ hη R hR u hu hE hd hact hloop Γ hΓ w hw c hconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
