import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Definitions.Def_FiniteEnergyPlane_Compactness
import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_loopAction_ccwLoop_eq_dlambdaEnergy
import Theorems.Thm_FiniteEnergyPlane_dlambdaEnergy_univ_eq_of_isNondegenerateEnd
import Theorems.Thm_FiniteEnergyPlane_energy_univ_eq_dlambdaEnergy_of_plane
import Theorems.Thm_FiniteEnergyPlane_exists_ne_of_isNondegenerateEnd
import Theorems.Thm_FiniteEnergyPlane_tendsto_loopAction_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_tendstoLocallyUniformlyOn_piDs_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_of_gradNorm_tendsto_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_at_infty_of_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_exists_loop_near_reebOrbit_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_pos_forall_disk_boundary_near_of_links
import Theorems.Thm_FiniteEnergyPlane_eventually_isCZAtLeast_three_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_cylInf_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_hasWindInfAt_one_of_tendstoLocallyUniformlyOn_piDs
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedPlane_of_tendstoCInftyLocOn_of_injective
import Theorems.Thm_FiniteEnergyPlane_exists_phase_eq_of_forall_close_shift
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_not_mem_range_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_piDs_ne_zero_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_isFastPlane_iff_hasWindInfAt_one
import Theorems.Thm_FiniteEnergyPlane_exists_eq_singleton_of_dlambdaEnergy_eq_zero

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

private theorem lm_dlambda_exterior (H : V 1 → ℝ) (w : ℂ → V 1) (T γ : ℝ) (hγ : 0 < γ) (hγT : γ < T)
    (htot : dlambdaEnergy H Set.univ w = ENNReal.ofReal T)
    (hball : dlambdaEnergy H (ball 0 1) w = ENNReal.ofReal (T - γ)) :
    dlambdaEnergy H {z | 1 < ‖z‖} w = ENNReal.ofReal γ := by
  have hadd := lh_dlambda_split H w
  rw [htot, hball] at hadd
  have h3 : ENNReal.ofReal T = ENNReal.ofReal (T - γ) + ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_add (by linarith) hγ.le]
    congr 1; ring
  rw [h3] at hadd
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hadd |>.symm


end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `proj H y = r • y` for the unique `r > 0` on the level. -/
private theorem cm_scale {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V n} (hy : y ≠ 0) :
    0 < scaleToS H y ∧ H (proj H y) = 1 ∧ proj H y ≠ 0 := by
  have h : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  have h1 : 0 < scaleToS H y := by rw [scaleToS, dif_pos h]; exact (Classical.choose_spec h).1
  refine ⟨h1, ?_, smul_ne_zero h1.ne' hy⟩
  rw [proj, scaleToS, dif_pos h]; exact (Classical.choose_spec h).2

private theorem cm_proj_unique {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V n} (hy : y ≠ 0)
    {r : ℝ} (hr : 0 < r) (h : H (r • y) = 1) : proj H y = r • y := by
  have h2 := cm_scale hH hy
  rw [proj, (hH.2.1 y hy).unique ⟨h2.1, h2.2.1⟩ ⟨hr, h⟩]

/-- The cones over the common image of two orbits on two levels agree. -/
private theorem cm_cone {n : ℕ} {H H' : V n → ℝ} (hH : IsStrictlyStarShapedLevel H)
    (hH' : IsStrictlyStarShapedLevel H') (P : ReebOrbit H) (P' : ReebOrbit H')
    (h : Set.range P'.x = Set.range P.x) {y : V n} (hy : y ≠ 0) (hP : proj H y ∈ Set.range P.x) :
    proj H' y ∈ Set.range P'.x := by
  have h1 := cm_scale hH hy
  have h2 : proj H y ∈ Set.range P'.x := h ▸ hP
  obtain ⟨τ, hτ⟩ := h2
  have h3 : H' (scaleToS H y • y) = 1 := by
    change H' (proj H y) = 1
    rw [← hτ]; exact P'.mem τ
  rw [cm_proj_unique hH' hy h1.1 h3]
  exact ⟨τ, hτ⟩

private theorem cm_circle_mul (z₀ : ℂ) (ρ t : ℝ) : z₀ + (ρ : ℂ) * ccwLoop 1 t = z₀ + ccwLoop ρ t := by
  simp [ccwLoop]

private theorem cm_circle_contDiff (z₀ : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (fun t => z₀ + ccwLoop ρ t) :=
  contDiff_const.add (lh_ccw_contDiff ρ)

private theorem cm_circle_periodic (z₀ : ℂ) (ρ : ℝ) : Function.Periodic (fun t => z₀ + ccwLoop ρ t) 1 := fun t => by
  simp only [lh_ccw_periodic ρ t]

private noncomputable def liouvilleL {n : ℕ} (x : V n) : V n →L[ℝ] ℝ := (1 / 2 : ℝ) • omegaL x

private theorem liouvilleL_apply {n : ℕ} (x v : V n) : liouvilleL x v = liouville x v := by
  simp [liouvilleL, omegaL_apply, liouville]; ring

/-- An orbit with the same parametrized loop as `P` has the same period. -/
private theorem cm_period_eq {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H) (c d : ℝ)
    (h : ∀ t : ℝ, Q.x (Q.T * t + c) = P.x (P.T * t + d)) : Q.T = P.T := by
  have hd : ∀ (R : ReebOrbit H) (e : ℝ), HasDerivAt (fun t : ℝ => R.x (R.T * t + e))
      (R.T • reeb H (R.x (R.T * 0 + e))) 0 := fun R e => by
    have h1 : HasDerivAt (fun t : ℝ => R.T * t + e) R.T 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul R.T).add_const e
    exact (R.hasDerivAt _).scomp (0 : ℝ) h1
  have h1 := hd Q c
  have h2 := hd P d
  rw [show (fun t : ℝ => Q.x (Q.T * t + c)) = fun t => P.x (P.T * t + d) from funext h] at h1
  have h3 := h1.unique h2
  rw [h 0] at h3
  have h4 := congrArg (liouvilleL (P.x (P.T * 0 + d))) h3
  have h5 := (reeb_spec H hH _ (P.mem (P.T * 0 + d))).2.1
  simp only [map_smul, liouvilleL_apply, h5, smul_eq_mul, mul_one] at h4
  exact h4

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem cm_proj_smul {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V n} (hy : y ≠ 0) {c : ℝ}
    (hc : 0 < c) : proj H (c • y) = proj H y := (proj_aCoord_smul_aux H hH c hc y hy).1

private theorem cm_disk {H H' : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) (hH' : IsStrictlyStarShapedLevel H')
    (J' : V 1 → V 1 →L[ℝ] V 1) (hJ' : IsCompatibleXiStructure H' J') (P : ReebOrbit H) (δ ε : ℝ)
    (hδ : ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T → ∀ c : ℝ,
        (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t : ℝ, ‖D (ccwLoop 1 t) - P.x (P.T * t + d)‖ ≤ ε)
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0) (huP : ∀ z, proj H (u z) ∉ Set.range P.x)
    (z₀ : ℂ) (ρ : ℝ) (Q : ReebOrbit H) (hQ : Q.T ≤ P.T) (c : ℝ)
    (hc : ∀ t, ‖loopInS H' u (fun t => z₀ + ccwLoop ρ t) t - Q.x (Q.T * t + c)‖ ≤ δ) :
    ∃ d : ℝ, ∀ t, ‖loopInS H' u (fun t => z₀ + ccwLoop ρ t) t - P.x (P.T * t + d)‖ ≤ ε := by
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H' hH' J' hJ'
  have e : ∀ t, proj H' (u (z₀ + (ρ : ℂ) * ccwLoop 1 t)) = loopInS H' u (fun t => z₀ + ccwLoop ρ t) t := fun t => by
    rw [cm_circle_mul]; rfl
  have h := hδ (fun z => proj H' (u (z₀ + (ρ : ℂ) * z))) ?_ ?_ Q hQ c (by simpa only [e] using hc)
  · simpa only [e] using h
  · exact hprojs.comp_contDiff (hu.comp (contDiff_const.add (contDiff_const.mul contDiff_id))) fun z => hu0 _
  · intro z _
    have h1 := cm_scale hH' (hu0 (z₀ + (ρ : ℂ) * z))
    refine ⟨h1.2.2, ?_⟩
    rw [show proj H' (u (z₀ + (ρ : ℂ) * z)) = scaleToS H' (u (z₀ + (ρ : ℂ) * z)) • u (z₀ + (ρ : ℂ) * z) from rfl,
      cm_proj_smul hH (hu0 _) h1.1]
    exact huP _

/-- Uniform convergence on `ℝ` of the projected loops on a circle. -/
private theorem cm_loop_unif {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n) (w : ℂ → V n)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W) (z₀ : ℂ) (ρ : ℝ) (hW' : ∀ t, z₀ + ccwLoop ρ t ∈ W)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t, ‖loopInS (Hs k) (v k) (fun t => z₀ + ccwLoop ρ t) t -
      loopInS H w (fun t => z₀ + ccwLoop ρ t) t‖ < ε := by
  have h := (tendsto_loopAction_of_level_tendsto H hH Hs hHs hconv W hW v w hv hw hw0 hvw _
    (cm_circle_contDiff z₀ ρ) hW').1 0
  simp only [iteratedDeriv_zero] at h
  have h2 := tendstoUniformly_of_periodic_aux _ _ (fun k t => by
      simp only [loopInS]; rw [lh_ccw_periodic ρ t]) (fun t => by
      simp only [loopInS]; rw [lh_ccw_periodic ρ t]) h
  filter_upwards [Metric.tendstoUniformly_iff.1 h2 ε hε] with k hk t
  have := hk t
  rwa [dist_comm, dist_eq_norm] at this

/-- If loops of `w` on circles converge to an orbit `Q`, then `Q` has the period of `P`. -/
private theorem cm_orbit_eq {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (W : Set ℂ) (w : ℂ → V 1)
    (hLP : ∀ ε > 0, ∃ δ > 0, ∀ (z₀ : ℂ) (ρ : ℝ), (∀ t, z₀ + ccwLoop ρ t ∈ W) → ∀ Q : ReebOrbit H, Q.T ≤ P.T →
      ∀ c : ℝ, (∀ t, ‖loopInS H w (fun t => z₀ + ccwLoop ρ t) t - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t, ‖loopInS H w (fun t => z₀ + ccwLoop ρ t) t - P.x (P.T * t + d)‖ ≤ ε)
    (z₀ : ℂ) (ρ : ℕ → ℝ) (hρ : ∀ᶠ j in atTop, ∀ t, z₀ + ccwLoop (ρ j) t ∈ W) (Q : ReebOrbit H) (hQ : Q.T ≤ P.T) (d : ℝ)
    (hconv : TendstoCInfty (fun j => loopInS H w (fun t => z₀ + ccwLoop (ρ j) t)) (fun t => Q.x (Q.T * t + d))) :
    Q.T = P.T := by
  have h0 := hconv 0
  simp only [iteratedDeriv_zero] at h0
  obtain ⟨c, hc⟩ := exists_phase_eq_of_forall_close_shift P.T_pos
    (continuous_iff_continuousAt.2 fun t => (P.hasDerivAt t).continuousAt) P.periodic P.T
    (fun j => loopInS H w (fun t => z₀ + ccwLoop (ρ j) t)) (fun t => Q.x (Q.T * t + d))
    (fun t => h0.tendsto_at t) (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hLP ε hε
      filter_upwards [hρ, Metric.tendstoUniformly_iff.1 h0 δ hδ] with j hj hj2
      refine h z₀ (ρ j) hj Q hQ d fun t => ?_
      have := hj2 t
      rw [dist_comm, dist_eq_norm] at this
      exact this.le)
  exact cm_period_eq hH P Q d c hc

private theorem cm_ball_ext {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (z₀ : ℂ) (ρ : ℝ) :
    dlambdaEnergy H (ball z₀ ρ) u + dlambdaEnergy H {z | ρ < ‖z - z₀‖} u ≤ dlambdaEnergy H Set.univ u := by
  have hm : MeasurableSet {z : ℂ | ρ < ‖z - z₀‖} :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - z₀‖)).measurableSet
  have hdisj : Disjoint (ball z₀ ρ) {z : ℂ | ρ < ‖z - z₀‖} := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rw [mem_ball, dist_eq_norm] at hz
    exact absurd hz (not_lt.2 (le_of_lt hz'))
  unfold dlambdaEnergy
  rw [← lintegral_union hm hdisj]
  exact lintegral_mono_set (Set.subset_univ _)

/-- `dλ`-energy outside a disk from the action on the boundary circle. -/
private theorem cm_ext_le {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (T : ℝ) (hT : 0 < T) (htot : dlambdaEnergy H Set.univ u = ENNReal.ofReal T)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    dlambdaEnergy H {z | ρ < ‖z - z₀‖} u ≤ ENNReal.ofReal (T - loopAction H u (fun t => z₀ + ccwLoop ρ t)) := by
  have h := cm_ball_ext H u z₀ ρ
  rw [htot] at h
  have hb : dlambdaEnergy H (ball z₀ ρ) u ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h)
  rw [loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset H hH J hJ Set.univ isOpen_univ u hu z₀ ρ hρ
    (Set.subset_univ _), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb]
  exact ENNReal.le_sub_of_add_le_left hb h

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the actions of `w` about a puncture `z₁` tend to the total energy, the `dλ`-energy of `w` vanishes. -/
private theorem cm_dlambda_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (T : ℝ) (hT : 0 < T) (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (htot : ∀ k, dlambdaEnergy (Hs k) Set.univ (u k) = ENNReal.ofReal T)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w (↑Γ)ᶜ) (hw0 : ∀ z ∈ ((↑Γ)ᶜ : Set ℂ), w z ≠ 0)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ)
    (z₁ : ℂ) (hz₁ : z₁ ∈ Γ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hcirc : ∀ ρ ∈ Set.Ioo 0 r₀, ∀ t, z₁ + ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ))
    (hact : ∀ ρ ∈ Set.Ioo 0 r₀, Tendsto (fun k => loopAction (Hs k) (u k) (fun t => z₁ + ccwLoop ρ t)) atTop
      (𝓝 (loopAction H w (fun t => z₁ + ccwLoop ρ t))))
    (hlim : Tendsto (fun ρ : ℝ => loopAction H w (fun t => z₁ + ccwLoop ρ t)) (𝓝[>] 0) (𝓝 T)) :
    dlambdaEnergy H (↑Γ)ᶜ w = 0 := by
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  set A : ℝ → ℝ := fun ρ => loopAction H w (fun t => z₁ + ccwLoop ρ t) with hA
  set W : ℝ → Set ℂ := fun ρ => (↑Γ)ᶜ ∩ {z | ρ < ‖z - z₁‖} with hW
  have hWo : ∀ ρ, IsOpen (W ρ) := fun ρ =>
    hUo.inter (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - z₁‖))
  have hE1 : ∀ (G : V 1 → ℝ) (f : ℂ → V 1) (B : Set ℂ),
      ∫⁻ z in B, ENNReal.ofReal (energyDensity G (fun _ => 1) f z) = dlambdaEnergy G B f := fun G f B => by
    simp [energyDensity, dlambdaDensity, dlambdaEnergy]
  have h1 : ∀ ρ ∈ Set.Ioo 0 r₀, dlambdaEnergy H (W ρ) w ≤ ENNReal.ofReal (T - A ρ) := by
    intro ρ hρ
    have hsub : W ρ ⊆ (↑Γ)ᶜ := Set.inter_subset_left
    have h2 := lintegral_energyDensity_le_liminf_of_level_tendsto H hH Hs hHs hconv (W ρ) (hWo ρ)
      (fun k z => c k • u k z) w (Eventually.of_forall fun k =>
        ⟨(((hu k).1.const_smul (c k)).mono (Set.subset_univ _)).of_le (by simp),
          fun z _ => smul_ne_zero (hc k).ne' ((hu k).2.1 z trivial)⟩)
      ((hw.mono hsub).of_le (by simp)) (fun z hz => hw0 z (hsub hz))
      (fun z hz => lh_conv_pointwise hvw (hsub hz)) (fun _ => 1) contDiff_const
    simp only [hE1] at h2
    refine h2.trans ?_
    have h3 : Tendsto (fun k => ENNReal.ofReal (T - loopAction (Hs k) (u k) (fun t => z₁ + ccwLoop ρ t))) atTop
        (𝓝 (ENNReal.ofReal (T - A ρ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub (hact ρ hρ))
    rw [← h3.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    have h4 := (lh_smul (Hs k) (hHs k) (Js k) (hJs k) (W ρ) (hWo ρ) (u k)
      (lh_fe_mono _ _ (Set.subset_univ _) _ (hu k)) (c k) (hc k)).2.2.2.2.2
    show dlambdaEnergy (Hs k) (W ρ) (fun z => c k • u k z) ≤ _
    rw [h4]
    exact (lintegral_mono_set Set.inter_subset_right).trans
      (cm_ext_le (Hs k) (hHs k) (Js k) (hJs k) (u k) (hu k) T hT (htot k) z₁ ρ hρ.1)
  have h0 : ∀ ρ' > 0, dlambdaEnergy H (W ρ') w = 0 := by
    intro ρ' hρ'
    have h3 : Tendsto (fun ρ => ENNReal.ofReal (T - A ρ)) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds (x := T) |>.sub hlim)
      rw [sub_self, ENNReal.ofReal_zero] at this
      exact this
    refine le_antisymm (ge_of_tendsto h3 ?_) bot_le
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ hρ')] with ρ hρ
    refine le_trans (lintegral_mono_set ?_) (h1 ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩)
    exact fun z hz => ⟨hz.1, lt_trans (hρ.2.trans_le (min_le_right _ _)) hz.2⟩
  have hcov : ((↑Γ)ᶜ : Set ℂ) ⊆ ⋃ n : ℕ, W (1 / ((n : ℝ) + 1)) := by
    intro z hz
    have hne : 0 < ‖z - z₁‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hz₁))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
    exact Set.mem_iUnion.2 ⟨n, hz, hn⟩
  refine le_antisymm ?_ bot_le
  calc dlambdaEnergy H (↑Γ)ᶜ w ≤ dlambdaEnergy H (⋃ n : ℕ, W (1 / ((n : ℝ) + 1))) w := lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, dlambdaEnergy H (W (1 / ((n : ℝ) + 1))) w := lintegral_iUnion_le _ _
    _ = 0 := by
        have h9 : ∀ n : ℕ, dlambdaEnergy H (W (1 / ((n : ℝ) + 1))) w = 0 := fun n => h0 _ Nat.one_div_pos_of_nat
        simp only [h9, tsum_zero]

/-- Uniform closeness of the loops of `u k` on large circles to parametrizations of `P`. -/
private theorem cm_close (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ) (P : ReebOrbit H) (γ : ℝ) (hγT : γ < P.T)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) = ENNReal.ofReal P.T)
    (htot : ∀ k, dlambdaEnergy (Hs k) Set.univ (u k) = ENNReal.ofReal P.T)
    (hlow : ∀ k, ∀ ρ, 1 ≤ ρ → P.T - γ ≤ loopAction (Hs k) (u k) (ccwLoop ρ))
    (hDP : ∀ ε > 0, ∃ δ > 0, ∀ k (z₀ : ℂ) (ρ : ℝ) (Q : ReebOrbit H), Q.T ≤ P.T → ∀ c : ℝ,
      (∀ t, ‖loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t, ‖loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t - P.x (P.T * t + d)‖ ≤ ε)
    (A : ℝ → ℝ) (hact : ∀ ρ, 1 < ρ → Tendsto (fun k => loopAction (Hs k) (u k) (ccwLoop ρ)) atTop (𝓝 (A ρ)))
    (hA : Tendsto A atTop (𝓝 P.T)) :
    ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ᶠ k in atTop, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := hDP ε hε
  obtain ⟨δ₁, hδ₁, h, hh, hS⟩ := exists_loop_near_reebOrbit_of_level_tendsto H hH Hs hHs hconv J hJ Js hJs hJconv
    P.T (P.T - γ) (by linarith) 0 δ hδ
  obtain ⟨R, hR1, hR⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hA.eventually (lt_mem_nhds (show P.T - δ₁ < P.T by linarith)))).exists
  refine ⟨R * Real.exp (2 * π * h), ?_⟩
  filter_upwards [hS, (hact R hR1).eventually (lt_mem_nhds hR)] with k hk hk2 ρ hρ
  have hR0 : 0 < R := by linarith
  have hexp : 1 ≤ Real.exp (2 * π * h) := Real.one_le_exp (by positivity)
  have hdl : dlambdaEnergy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < ρ * Real.exp (2 * π * h)} (u k) ≤ ENNReal.ofReal δ₁ := by
    have h1 := cm_ext_le (Hs k) (hHs k) (Js k) (hJs k) (u k) (hu k) P.T P.T_pos (htot k) 0 R hR0
    simp only [zero_add, sub_zero] at h1
    refine (lintegral_mono_set fun z hz => hz.1).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    change P.T - loopAction (Hs k) (u k) (ccwLoop R) ≤ δ₁
    linarith
  obtain ⟨Q, hQ, c, hc⟩ := hk R (ρ * Real.exp (2 * π * h)) (u k) hR0
    (lh_fe_mono _ _ (Set.subset_univ _) _ (hu k))
    ((iSup₂_mono fun φ _ => lintegral_mono_set (Set.subset_univ _)).trans (hE k).le) hdl
    (fun σ hσ _ => hlow k σ (by linarith)) ρ hρ le_rfl
  · have h0 := hc 0 le_rfl
    simp only [iteratedDeriv_zero] at h0
    have := hD k 0 ρ Q hQ c (by simpa only [zero_add] using h0)
    simpa only [zero_add] using this

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

set_option maxHeartbeats 1000000 in
private theorem cm_core (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (hczs : ∀ k, (Ps k).IsCZAtLeast 3)
    (hC : ∀ ε > 0, ∃ δ > 0, ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T → ∀ c : ℝ,
        (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t : ℝ, ‖D (ccwLoop 1 t) - P.x (P.T * t + d)‖ ≤ ε)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (K : Set (V 1)) (hK₀ : (0 : V 1) ∉ K) (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ embeddedFastPlaneSet (Hs k) (Js k) (Ps k) K γ)
    (y : V 1) (hyK : y ∈ K) (hy : Tendsto (fun k => u k 0) atTop (𝓝 y))
    (Γ : Finset ℂ) (hΓ : ∀ z ∈ Γ, ‖z‖ ≤ 1) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ)
    (hblow : ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm (Hs k) (u k) (ζ k)) atTop atTop) :
    ∃ v ∈ embeddedFastPlaneSet H J P K γ, JHolomorphic.TendstoCInftyLocOn u v Set.univ := by
  classical
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  have hf : ∀ k, u k ∈ fastPlaneSet (Hs k) (Js k) (Ps k) K γ := fun k => (hu k).1
  have hfe : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k) := fun k => (hf k).1.1
  have hsm : ∀ k, ContDiff ℝ ∞ (u k) := fun k => contDiffOn_univ.1 (hfe k).1
  have hne : ∀ k z, u k z ≠ 0 := fun k z => (hfe k).2.1 z trivial
  have hy0 : y ≠ 0 := fun h => hK₀ (h ▸ hyK)
  have hEE : ∀ k, energy (Hs k) Set.univ (u k) = ENNReal.ofReal P.T ∧
      dlambdaEnergy (Hs k) Set.univ (u k) = ENNReal.ofReal P.T := fun k => by
    rw [← hPT k]; exact lh_energy (Hs k) (hHs k) (Js k) (hJs k) (hf k)
  have hac : ∀ k, (∀ ρ, 0 < ρ → loopAction (Hs k) (u k) (ccwLoop ρ) ≤ P.T) ∧
      loopAction (Hs k) (u k) (ccwLoop 1) = P.T - γ ∧
      ∀ ρ, 1 ≤ ρ → P.T - γ ≤ loopAction (Hs k) (u k) (ccwLoop ρ) := fun k => by
    rw [← hPT k]; exact lh_action (Hs k) (hHs k) (Js k) (hJs k) (hf k) hγ (by rw [hPT k]; exact hγT)
  -- the planes avoid the cone over `P`
  have havoid : ∀ k z, proj H (u k z) ∉ Set.range P.x := fun k z h =>
    proj_not_mem_range_of_isFastPlane (Hs k) (hHs k) (Js k) (hJs k) (Ps k) (hczs k) (u k) (hf k).1 (hf k).2.1
      (hu k).2 z (cm_cone hH (hHs k) P (Ps k) (hPs k) (hne k z) h)
  have hDP : ∀ ε > 0, ∃ δ > 0, ∀ k (z₀ : ℂ) (ρ : ℝ) (Q : ReebOrbit H), Q.T ≤ P.T → ∀ c : ℝ,
      (∀ t, ‖loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t, ‖loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t - P.x (P.T * t + d)‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hC ε hε
    exact ⟨δ, hδ, fun k z₀ ρ Q hQ c hc => cm_disk hH (hHs k) (Js k) (hJs k) P δ ε h (u k) (hsm k) (hne k)
      (havoid k) z₀ ρ Q hQ c hc⟩
  -- loops and actions
  have hV : ∀ k, ContDiffOn ℝ ∞ (fun z => c k • u k z) (↑Γ)ᶜ ∧ ∀ z ∈ ((↑Γ)ᶜ : Set ℂ), c k • u k z ≠ 0 := fun k =>
    ⟨((hsm k).const_smul (c k)).contDiffOn, fun z _ => smul_ne_zero (hc k).ne' (hne k z)⟩
  have hloop : ∀ (z₀ : ℂ) (ρ : ℝ), (∀ t, z₀ + ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ)) → ∀ ε > 0, ∀ᶠ k in atTop, ∀ t,
      ‖loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t - loopInS H w (fun t => z₀ + ccwLoop ρ t) t‖ < ε := by
    intro z₀ ρ hz ε hε
    have := cm_loop_unif H hH Hs hHs hconv _ hUo (fun k z => c k • u k z) w hV hw.1 hw.2.1 hvw z₀ ρ hz ε hε
    filter_upwards [this] with k hk t
    have e := lh_loopInS_smul (Hs k) (hHs k) (u k) (c k) (hc k) (fun t => z₀ + ccwLoop ρ t) (fun t => hne k _)
    rw [← e]; exact hk t
  have hactc : ∀ (z₀ : ℂ) (ρ : ℝ), (∀ t, z₀ + ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ)) →
      Tendsto (fun k => loopAction (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t)) atTop
        (𝓝 (loopAction H w (fun t => z₀ + ccwLoop ρ t))) := by
    intro z₀ ρ hz
    have := (tendsto_loopAction_of_level_tendsto H hH Hs hHs hconv _ hUo (fun k z => c k • u k z) w hV hw.1 hw.2.1 hvw _
      (cm_circle_contDiff z₀ ρ) hz).2
    refine this.congr fun k => ?_
    exact lh_loopAction_smul (Hs k) (hHs k) (u k) (c k) (hc k) (fun t => z₀ + ccwLoop ρ t) (fun t => hne k _)
  have hact0 : ∀ ρ : ℝ, (∀ t, ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ)) →
      Tendsto (fun k => loopAction (Hs k) (u k) (ccwLoop ρ)) atTop (𝓝 (loopAction H w (ccwLoop ρ))) := by
    intro ρ hz
    have := hactc 0 ρ (by simpa only [zero_add] using hz)
    simpa only [zero_add] using this
  have hLP : ∀ ε > 0, ∃ δ > 0, ∀ (z₀ : ℂ) (ρ : ℝ), (∀ t, z₀ + ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ)) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T →
      ∀ c : ℝ, (∀ t, ‖loopInS H w (fun t => z₀ + ccwLoop ρ t) t - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t, ‖loopInS H w (fun t => z₀ + ccwLoop ρ t) t - P.x (P.T * t + d)‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hDP (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun z₀ ρ hz Q hQ e he => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := ((hloop z₀ ρ hz (δ / 2) (half_pos hδ)).and (hloop z₀ ρ hz (ε / 2) (half_pos hε))).exists
    obtain ⟨d, hd⟩ := h k z₀ ρ Q hQ e fun t => by
      have := norm_sub_le_norm_sub_add_norm_sub (loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t)
        (loopInS H w (fun t => z₀ + ccwLoop ρ t) t) (Q.x (Q.T * t + e))
      linarith [he t, hk1 t]
    refine ⟨d, fun t => ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub (loopInS H w (fun t => z₀ + ccwLoop ρ t) t)
        (loopInS (Hs k) (u k) (fun t => z₀ + ccwLoop ρ t) t) (P.x (P.T * t + d))
    have h2 := hk2 t
    rw [norm_sub_rev] at h2
    linarith [hd t]
  -- large circles
  have hbig : ∀ ρ : ℝ, 1 < ρ → ∀ t, ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ) := fun ρ hρ t ht => by
    have := hΓ _ ht
    rw [lh_ccw_norm ρ t (by linarith)] at this
    linarith
  obtain ⟨T, hT1, hT2, hTlim, hTsub⟩ := exists_reebOrbit_at_infty_of_isFiniteEnergyCurve H hH J hJ P.T (P.T - γ)
    (by linarith) 1 zero_le_one w
    (lh_fe_mono H J (show {z : ℂ | 1 < ‖z‖} ⊆ ((↑Γ)ᶜ : Set ℂ) from
      fun z hz hz' => absurd (hΓ z hz') (not_le.2 hz)) w hw)
    (fun ρ hρ => ⟨ge_of_tendsto' (hact0 ρ (hbig ρ hρ)) fun k => (hac k).2.2 ρ hρ.le,
      le_of_tendsto' (hact0 ρ (hbig ρ hρ)) fun k => (hac k).1 ρ (by linarith)⟩)
  have hTP : T = P.T := by
    obtain ⟨φ, -, Q, hQ, d, hd⟩ := hTsub (fun j => (j : ℝ) + 2)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [← hQ]
    refine cm_orbit_eq hH P (↑Γ)ᶜ w hLP 0 (fun j => (φ j : ℝ) + 2) (Eventually.of_forall fun j t => ?_) Q
      (hQ.trans_le hT2) d (by simpa only [zero_add] using hd)
    rw [zero_add]
    exact hbig _ (by have : (0 : ℝ) ≤ φ j := Nat.cast_nonneg _
                     linarith) t
  rw [hTP] at hTlim
  -- the end at infinity
  have hclose := cm_close H hH Hs hHs hconv J hJ Js hJs hJconv P γ hγT u hfe (fun k => (hEE k).1) (fun k => (hEE k).2)
    (fun k => (hac k).2.2) hDP (fun ρ => loopAction H w (ccwLoop ρ)) (fun ρ hρ => hact0 ρ (hbig ρ hρ)) hTlim
  have hend := isNondegenerateEnd_cylInf_of_level_tendsto H hH Hs hHs hconv J hJ Js hJs hJconv P hP hcz Ps hPs hPT u
    (fun k => (hf k).1) (fun k => (hf k).2.1) hclose Γ w hw c hc hvw
  have hptw : ∀ z, z ∉ Γ → Tendsto (fun k => c k • u k z) atTop (𝓝 (w z)) := fun z hz =>
    (lh_conv_pointwise hvw (show z ∈ ((↑Γ)ᶜ : Set ℂ) by simpa using hz)).1
  have hact1 : (∀ t, ccwLoop 1 t ∈ ((↑Γ)ᶜ : Set ℂ)) → loopAction H w (ccwLoop 1) = P.T - γ := fun hmem => by
    have hlim := hact0 1 hmem
    simp only [(hac _).2.1] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hB : ∀ z ∈ Γ, Tendsto (fun z => aCoord H (w z)) (𝓝[≠] z) atBot ∧
      ∃ Q : ReebOrbit H, Q.T ≤ P.T ∧
        Tendsto (fun ρ : ℝ => loopAction H w (fun t => z + ccwLoop ρ t)) (𝓝[>] 0) (𝓝 Q.T) ∧
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ ∃ d : ℝ,
          TendstoCInfty (fun j => loopInS H w (fun t => z + ccwLoop (ρ j) t))
            (fun t => Q.x (Q.T * t + d)) := fun z hz => by
    obtain ⟨ζ, hζ, hb⟩ := hblow z hz
    exact exists_reebOrbit_of_gradNorm_tendsto_of_level_tendsto H hH Hs hHs hconv J hJ Js hJs hJconv P.T Γ w hw u hfe
      (fun k => (hEE k).1.le) c hc hvw z hz ζ hζ hb
  -- no punctures
  have hΓe : Γ = ∅ := by
    by_contra hneΓ
    obtain ⟨z₁, hz₁⟩ := Finset.nonempty_iff_ne_empty.2 hneΓ
    obtain ⟨-, Q, hQ, hQact, ρ, hρ0, hρ, d, hd⟩ := hB z₁ hz₁
    -- small circles about `z₁`
    obtain ⟨r₀, hr₀, hcirc⟩ : ∃ r₀ > 0, ∀ ρ ∈ Set.Ioo 0 r₀, ∀ t, z₁ + ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ) := by
      have hcl : IsClosed ((↑(Γ.erase z₁)) : Set ℂ) := (Γ.erase z₁).finite_toSet.isClosed
      obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z₁ (by simp)
      refine ⟨r₀, hr₀, fun ρ hρ t ht => ?_⟩
      have hn := lh_ccw_norm ρ t hρ.1
      refine hb (show z₁ + ccwLoop ρ t ∈ ball z₁ r₀ by simpa [hn] using hρ.2) ?_
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => ?_, ht⟩)
      have h0 : ccwLoop ρ t = 0 := by simpa using h
      rw [h0, norm_zero] at hn
      exact hρ.1.ne hn
    have hQT : Q.T = P.T := cm_orbit_eq hH P (↑Γ)ᶜ w hLP z₁ ρ
      ((hρ.eventually (gt_mem_nhds hr₀)).mono fun j hj => hcirc _ ⟨hρ0 j, hj⟩) Q hQ d hd
    rw [hQT] at hQact
    have hd0 := cm_dlambda_zero H hH Hs hHs hconv Js hJs P.T P.T_pos u hfe (fun k => (hEE k).2) Γ w hw.1 hw.2.1 c hc hvw
      z₁ hz₁ r₀ hr₀ hcirc (fun ρ hρ => hactc z₁ ρ (hcirc ρ hρ)) hQact
    obtain ⟨z₂, hΓ₂, hz, hact₂⟩ := exists_eq_singleton_of_dlambdaEnergy_eq_zero H hH J hJ Γ w hw P
      hP hend hTlim (fun z hz => (hB z hz).1) hd0
    have hnorm : ‖z₂‖ ≤ 1 := hΓ z₂ (by rw [hΓ₂]; exact Finset.mem_singleton_self _)
    have hnorm1 : ‖z₂‖ = 1 := by
      by_contra hne'
      have hlt : ‖z₂‖ < 1 := lt_of_le_of_ne hnorm hne'
      have h1 := hact₂ 1 hlt
      rw [hact1 fun t ht => ?_] at h1
      · linarith
      · have h2 : ccwLoop 1 t = z₂ := by
          rw [hΓ₂] at ht
          simpa using ht
        have h3 := lh_ccw_norm 1 t one_pos
        rw [h2] at h3
        linarith
    have h0Γ : (0 : ℂ) ∉ Γ := by
      rw [hΓ₂, Finset.mem_singleton]
      rintro rfl
      simp at hnorm1
    obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
    have hopen0 : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
    have h1 : Tendsto (fun k => proj H (u k 0)) atTop (𝓝 (proj H y)) :=
      (hprojs.continuousOn.continuousAt (hopen0.mem_nhds hy0)).tendsto.comp hy
    have h2 : Tendsto (fun k => proj H (c k • u k 0)) atTop (𝓝 (proj H (w 0))) :=
      (hprojs.continuousOn.continuousAt (hopen0.mem_nhds (hw.2.1 0 (by simpa using h0Γ)))).tendsto.comp (hptw 0 h0Γ)
    simp only [cm_proj_smul hH (hne _ _) (hc _)] at h2
    refine hKP y hyK ?_
    rw [tendsto_nhds_unique h1 h2]
    exact (hz 0 h0Γ).1
  subst hΓe
  simp only [Finset.coe_empty, Set.compl_empty] at hw hvw
  -- the translations converge
  have hw00 : w 0 ≠ 0 := hw.2.1 0 trivial
  obtain ⟨a, ha, hca⟩ : ∃ a : ℝ, 0 < a ∧ Tendsto (fun k => (c k)⁻¹) atTop (𝓝 a) := by
    refine ⟨‖y‖ / ‖w 0‖, div_pos (norm_pos_iff.2 hy0) (norm_pos_iff.2 hw00), ?_⟩
    have := hy.norm.div (hptw 0 (by simp)).norm (norm_ne_zero_iff.2 hw00)
    refine this.congr fun k => ?_
    have h3 : ‖u k 0‖ ≠ 0 := norm_ne_zero_iff.2 (hne k 0)
    have h4 := (hc k).ne'
    simp only [Pi.div_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hc k)]
    field_simp
  set v : ℂ → V 1 := fun z => a • w z with hv
  have hconvu : JHolomorphic.TendstoCInftyLocOn u v Set.univ := by
    have h := lh_conv_smul isOpen_univ (fun k => ((hsm k).const_smul (c k)).contDiffOn) hw.1 hvw hca
    have e : (fun k z => (c k)⁻¹ • c k • u k z) = u := by
      funext k z
      rw [smul_smul, inv_mul_cancel₀ (hc k).ne', one_smul]
    rwa [e] at h
  obtain ⟨hvfe, hvp, hva, -, -, -⟩ := lh_smul H hH J hJ Set.univ isOpen_univ w hw a ha
  have hendW : endW H v cylInf = endW H w cylInf := by
    funext p; exact hvp _ trivial
  have hvend : IsNondegenerateEnd H v cylInf P 1 := by
    obtain ⟨d, c', b, hb, h1, h2⟩ := hend
    refine ⟨d + Real.log a / 2, c', b, hb, fun ε hε => ?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := h1 ε hε
      refine ⟨s₀, fun s hs t => ?_⟩
      have := hs₀ s hs t
      have e : endA H v cylInf (s, t) - 1 * P.T * s - (d + Real.log a / 2) =
          endA H w cylInf (s, t) - 1 * P.T * s - d := by
        rw [show endA H v cylInf (s, t) = endA H w cylInf (s, t) + Real.log a / 2 from hva _ trivial]; ring
      show ‖endA H v cylInf (s, t) - 1 * P.T * s - (d + Real.log a / 2)‖ ≤ ε
      rw [e]
      exact this
    · rw [hendW]; exact h2
  have hvsm : ContDiff ℝ ∞ v := contDiffOn_univ.1 hvfe.1
  -- fast
  obtain ⟨hg1, -, hg3⟩ := tendstoLocallyUniformlyOn_piDs_of_level_tendsto H hH Hs hHs hconv Set.univ isOpen_univ u v
    (fun k => ⟨(hfe k).1, (hfe k).2.1⟩) hvfe.1 hvfe.2.1 hconvu
  have hwind := hasWindInfAt_one_of_tendstoLocallyUniformlyOn_piDs H hH J hJ v hvfe P hvend
    (fun k => piDs (Hs k) (u k)) (fun k => continuousOn_univ.1 (hg1 k))
    (fun k z => piDs_ne_zero_of_isFastPlane (Hs k) (hHs k) (Js k) (hJs k) (u k) (hf k).1 z) hg3
  have hfast : IsFastPlane H J v := (isFastPlane_iff_hasWindInfAt_one H hH J hJ v hvfe P hP hvend).2 hwind
  refine ⟨v, ⟨⟨hfast, hvend, ?_, ?_⟩, ?_⟩, hconvu⟩
  · rw [← tendsto_nhds_unique hy (lh_conv_pointwise hconvu (Set.mem_univ (0 : ℂ))).1]
    exact hyK
  · have htot := dlambdaEnergy_univ_eq_of_isNondegenerateEnd H hH J hJ v hvfe P hvend
    refine lm_dlambda_exterior H v P.T γ hγ hγT htot ?_
    have h1 : loopAction H v (ccwLoop 1) = P.T - γ := by
      rw [lh_loopAction_smul H hH w a ha _ (fun t => hw.2.1 _ trivial)]
      exact hact1 (by simp)
    rw [loopAction_ccwLoop_eq_dlambdaEnergy H hH J hJ v hvfe 1 one_pos] at h1
    have hfin : dlambdaEnergy H (ball 0 1) v ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal P.T) ENNReal.ofReal_ne_top ?_
      rw [← htot]
      exact lintegral_mono_set (Set.subset_univ _)
    rw [← h1, ENNReal.ofReal_toReal hfin]
  · exact isEmbeddedPlane_of_tendstoCInftyLocOn_of_injective H hH J hJ u v hsm (fun k => (hu k).2.1) hfast hconvu

private theorem exists_subseq_tendsto_embeddedFastPlane_of_tendsto_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (γ : ℝ) (hγ : 0 < γ) (hγT : ∀ Q : ReebOrbit H, γ < Q.T)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K) (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ embeddedFastPlaneSet (Hs k) (Js k) (Ps k) K γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ embeddedFastPlaneSet H J P K γ,
      JHolomorphic.TendstoCInftyLocOn (fun k => u (φ k)) v Set.univ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_isCZAtLeast_three_of_level_tendsto H hH Hs hHs hconv P hcz Ps hPs hPT)
  have hN' : StrictMono fun k : ℕ => k + N := fun a b h => Nat.add_lt_add_right h N
  obtain ⟨y, hyK, ψ, hψ, hy⟩ := hK.tendsto_subseq (x := fun k => u (k + N) 0) (fun k => (hu _).1.2.2.1)
  set χ : ℕ → ℕ := fun k => ψ k + N with hχ
  have hχm : StrictMono χ := hN'.comp hψ
  have hEE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal P.T := fun k => by
    rw [← hPT k]; exact (lh_energy (Hs k) (hHs k) (Js k) (hJs k) (hu k).1).1.le
  obtain ⟨φ, hφ, Γ, hΓ, w, hw, -, hvw, hblow⟩ := exists_subseq_tendstoCInftyLocOn_of_level_tendsto H hH
    (fun k => Hs (χ k)) (fun k => hHs _) (lh_conv_subseq hconv hχm.tendsto_atTop) J hJ
    (fun k => Js (χ k)) (fun k => hJs _) (lh_conv_subseq hJconv hχm.tendsto_atTop) P.T γ hγ (fun Q _ => hγT Q)
    (fun k => u (χ k)) (fun k => (hu _).1.1.1) (fun k => hEE _) (fun k => (hu _).1.2.2.2.le)
  have hm : StrictMono fun k => χ (φ k) := hχm.comp hφ
  refine ⟨fun k => χ (φ k), hm, ?_⟩
  exact cm_core H hH (fun k => Hs (χ (φ k))) (fun k => hHs _) (lh_conv_subseq hconv hm.tendsto_atTop) J hJ
    (fun k => Js (χ (φ k))) (fun k => hJs _) (lh_conv_subseq hJconv hm.tendsto_atTop) P hP hcz
    (fun k => Ps (χ (φ k))) (fun k => hPs _) (fun k => hPT _) (fun k => hN _ (Nat.le_add_left _ _))
    (fun ε hε => exists_pos_forall_disk_boundary_near_of_links H hH P hP P' hP' hPP' hlink ε hε)
    γ hγ (hγT P) K hK₀ hKP (fun k => u (χ (φ k))) (fun k => hu _) y hyK (hy.comp hφ.tendsto_atTop) Γ hΓ w hw
    _ (fun k => Real.exp_pos _) hvw hblow

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (γ : ℝ) (hγ : 0 < γ) (hγT : ∀ Q : ReebOrbit H, γ < Q.T)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K) (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ embeddedFastPlaneSet (Hs k) (Js k) (Ps k) K γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ embeddedFastPlaneSet H J P K γ,
      JHolomorphic.TendstoCInftyLocOn (fun k => u (φ k)) v Set.univ :=
  exists_subseq_tendsto_embeddedFastPlane_of_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv P hP hcz Ps hPs hPT P' hP' hPP' hlink γ hγ hγT K hK hK₀ hKP u hu

end

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Compactness of embedded fast planes for converging contact forms, with a possibly degenerate limit (Hryniewicz (2014),
§ 3.3, proof of Lemma 3.14). Let `Hs k → H` and `Js k → J` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels and compatible
structures. Let `P` be a prime periodic Reeb orbit of `H` of Conley–Zehnder index at least `3`, and let `Ps k` be periodic
orbits of `Hs k` with the same image and the same period. Suppose that every periodic orbit of `H` with another image
links `P` non-trivially (`P` is given as the orbit `P'` of the Hamiltonian flow), and let `γ > 0` be smaller than
every period of `H`. Let `K ⊂ ℝ⁴ \ {0}` be compact and disjoint from the cone over the image of `P`. Then every sequence
`u k ∈ Λ(K, Ps k)` of embedded fast finite-energy planes for `(Hs k, Js k)` with `dλ`-energy `γ` outside the unit disk has a
subsequence converging in `C^∞_loc(ℂ)` to an element of `Λ(K, P)` for `(H, J)`. -/
theorem exists_subseq_tendsto_embeddedFastPlane_of_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (γ : ℝ) (hγ : 0 < γ) (hγT : ∀ Q : ReebOrbit H, γ < Q.T)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K) (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ embeddedFastPlaneSet (Hs k) (Js k) (Ps k) K γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ embeddedFastPlaneSet H J P K γ,
      JHolomorphic.TendstoCInftyLocOn (fun k => u (φ k)) v Set.univ := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv P hP hcz Ps hPs hPT P' hP' hPP' hlink γ hγ hγT K hK hK₀ hKP u hu
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
