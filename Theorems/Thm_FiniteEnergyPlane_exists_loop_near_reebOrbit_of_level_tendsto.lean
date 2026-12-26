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
import Theorems.Thm_FiniteEnergyPlane_exists_period_lower_bound
import Theorems.Thm_FiniteEnergyPlane_eq_trivialCylinder_of_dlambdaEnergy_eq_zero
import Theorems.Thm_FiniteEnergyPlane_trivialCylinder_loop_spec
import Theorems.Thm_FiniteEnergyPlane_ofReal_loopAction_ccwLoop_le_energy
import Theorems.Thm_FiniteEnergyPlane_tendsto_loopAction_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le_of_level_tendsto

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

/-- The loop of a curve on the punctured plane with vanishing `dλ`-energy and positive action. -/
private theorem cs_limit {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (C η : ℝ) (hη : 0 < η) (w : ℂ → V n)
    (hw : IsFiniteEnergyCurve H J {z | z ≠ 0} w) (hE : energy H {z | z ≠ 0} w ≤ ENNReal.ofReal C)
    (hd : dlambdaEnergy H {z | z ≠ 0} w = 0) (hact : η ≤ loopAction H w (ccwLoop 1)) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∃ c : ℝ, loopInS H w (ccwLoop 1) = fun t => Q.x (Q.T * t + c) := by
  have hc0 : ∀ t, ccwLoop 1 t ≠ 0 := fun t => norm_pos_iff.1 (by rw [lh_ccw_norm 1 t one_pos]; exact one_pos)
  have hnc : ∃ z₁ : ℂ, z₁ ≠ 0 ∧ ∃ z₂ : ℂ, z₂ ≠ 0 ∧ w z₁ ≠ w z₂ := by
    by_contra hcon
    push_neg at hcon
    have h1 : loopInS H w (ccwLoop 1) = fun _ => proj H (w 1) := by
      funext t
      simp only [loopInS, hcon _ (hc0 t) 1 one_ne_zero]
    have h2 : loopAction H w (ccwLoop 1) = 0 := by
      unfold loopAction
      rw [h1]
      simp [← omegaL_apply, liouville]
    linarith
  obtain ⟨P, k, hk, c, hc, hwc⟩ := eq_trivialCylinder_of_dlambdaEnergy_eq_zero H hH J hJ w hw hnc hd
  obtain ⟨ha, c', hloop, hA⟩ := trivialCylinder_loop_spec H hH P k c hc
  have e1 : loopInS H w (ccwLoop 1) = loopInS H (fun z => trivialCylinder P (c * z ^ k)) (ccwLoop 1) := by
    funext t
    simp only [loopInS, hwc _ (hc0 t)]
  have e2 : loopAction H w (ccwLoop 1) = k * P.T := by
    rw [← hA]; simp only [loopAction, e1]
  have hT : 0 < (k : ℝ) * P.T := by rw [← e2]; exact hη.trans_le hact
  have hk0 : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right P.T_pos).1 hT
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hneg : Tendsto (fun z => aCoord H (w z)) (𝓝[≠] 0) atBot := by
    have h1 : Tendsto (fun z : ℂ => ‖c * z ^ k‖) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk1.le
        have hm : m ≠ 0 := by rintro rfl; simp at hk1
        have hcont : Continuous fun z : ℂ => ‖c * z ^ (m : ℤ)‖ := by
          simp only [zpow_natCast]; fun_prop
        have := hcont.tendsto 0
        simp only [zpow_natCast, zero_pow hm, mul_zero, norm_zero] at this
        simpa only [zpow_natCast] using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.2 (mul_ne_zero hc (zpow_ne_zero _ hz))
    have h2 := (Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot
      (show 0 < P.T / (2 * π) from div_pos P.T_pos (by positivity))
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hwc z hz, (ha z hz).2]
    rfl
  have hle := (ofReal_loopAction_ccwLoop_le_energy H hH J hJ w hw hneg 1 one_pos).trans hE
  rw [e2] at hle
  have hTC : (k : ℝ) * P.T ≤ C := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
    · exact h
    · exact absurd h (not_le.2 hT)
  have hper : Function.Periodic P.x P.T := P.periodic
  refine ⟨⟨P.x, k * P.T, hT, P.mem, P.hasDerivAt, fun τ => hper.int_mul k τ⟩, hTC, c', ?_⟩
  rw [e1]
  funext t
  exact hloop t

private theorem exists_loop_near_reebOrbit_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C η : ℝ) (hη : 0 < η) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ h > 0, ∀ᶠ k in atTop, ∀ (R R' : ℝ) (u : ℂ → V n), 0 < R →
      IsFiniteEnergyCurve (Hs k) (Js k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u →
      energy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal C →
      dlambdaEnergy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal δ →
      (∀ ρ : ℝ, R < ρ → ρ < R' → η ≤ loopAction (Hs k) u (ccwLoop ρ)) →
      ∀ ρ : ℝ, R * Real.exp (2 * π * h) ≤ ρ → ρ * Real.exp (2 * π * h) ≤ R' →
        ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∃ c : ℝ, ∀ i ≤ m, ∀ t : ℝ,
          ‖iteratedDeriv i (loopInS (Hs k) u (ccwLoop ρ)) t -
            iteratedDeriv i (fun t => Q.x (Q.T * t + c)) t‖ ≤ ε := by
  classical
  by_contra hcon
  push_neg at hcon
  have hseq := fun j : ℕ => (((hcon (1 / ((j : ℝ) + 1)) (by positivity) ((j : ℝ) + 1) (by positivity)).and_eventually
    (eventually_ge_atTop j)).exists)
  choose κ hκ' hκ using hseq
  choose R R' u hR0 hfe hEu hdu hau ρ hρ hρ' hfar using hκ'
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  have hHc : JHolomorphic.TendstoCInftyLocOn (fun k => Hs (κ k)) H Set.univ := fun K hK hKc m u hu =>
    hκt.eventually (hconv K hK hKc m u hu)
  have hJc : JHolomorphic.TendstoCInftyLocOn (fun k => Js (κ k)) J Set.univ := fun K hK hKc m u hu =>
    hκt.eventually (hJconv K hK hKc m u hu)
  -- the radii
  set r : ℕ → ℝ := fun k => Real.exp (-(2 * π * ((k : ℝ) + 1))) with hr
  have hrpos : ∀ k, 0 < r k := fun k => Real.exp_pos _
  have hranti : Antitone r := by
    intro a b hab
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have := Real.pi_pos
    nlinarith
  have hrlim : Tendsto r atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    refine Tendsto.const_mul_atTop (by positivity) ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hρpos : ∀ k, 0 < ρ k := fun k =>
    lt_of_lt_of_le (mul_pos (hR0 k) (Real.exp_pos _)) (hρ k)
  have hrρ : ∀ k, R k ≤ r k * ρ k := by
    intro k
    have h1 := hρ k
    have h2 : r k * Real.exp (2 * π * ((k : ℝ) + 1)) = 1 := by
      rw [← Real.exp_add]; simp [hr]
    calc R k = r k * (R k * Real.exp (2 * π * ((k : ℝ) + 1))) := by
          rw [mul_left_comm, h2, mul_one]
      _ ≤ r k * ρ k := mul_le_mul_of_nonneg_left h1 (hrpos k).le
  have hrρ' : ∀ k, (r k)⁻¹ * ρ k ≤ R' k := by
    intro k
    have h1 := hρ' k
    have h2 : (r k)⁻¹ = Real.exp (2 * π * ((k : ℝ) + 1)) := by
      simp only [hr, Real.exp_neg, inv_inv]
    rw [h2, mul_comm]; exact h1
  have hrlt1 : ∀ k, r k < 1 := by
    intro k
    calc r k < Real.exp 0 := Real.exp_lt_exp.2 (neg_lt_zero.2 (by positivity))
      _ = 1 := Real.exp_zero
  -- the domains
  set U : ℕ → Set ℂ := fun k => {z | r k < ‖z‖ ∧ ‖z‖ < (r k)⁻¹} with hU
  have hUo : ∀ k, IsOpen (U k) := fun k =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAo : ∀ k, IsOpen {z : ℂ | R k < ‖z‖ ∧ ‖z‖ < R' k} := fun k =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hrinv : Tendsto (fun k => (r k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hrlim, Eventually.of_forall fun k => hrpos k⟩)
  have hUW : ∀ K ⊆ {z : ℂ | z ≠ 0}, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k := by
    intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ => Set.empty_subset _
    obtain ⟨x, hx, hxm⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨y, hy, hym⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    filter_upwards [hrlim.eventually (gt_mem_nhds (norm_pos_iff.2 (hK hx))),
      hrinv.eventually (eventually_gt_atTop ‖y‖)] with k h1 h2 z hz
    exact ⟨h1.trans_le (hxm hz), lt_of_le_of_lt (hym hz) h2⟩
  -- the rescalings
  set c : ℕ → ℝ := fun k => Real.exp (-2 * aCoord (Hs (κ k)) (u k ((ρ k : ℝ) : ℂ))) with hc
  have hcpos : ∀ k, 0 < c k := fun k => Real.exp_pos _
  set v : ℕ → ℂ → V n := fun k z => c k • u k (0 + ρ k • z) with hv
  have hres := fun k => rescale_isFiniteEnergyCurve (Hs (κ k)) (hHs _) (Js (κ k)) (hJs _) {z : ℂ | R k < ‖z‖ ∧ ‖z‖ < R' k}
    (hAo k) (u k) (hfe k) 0 (ρ k) (hρpos k) (c k) (hcpos k)
  have hnormρ : ∀ k (z : ℂ), ‖(0 : ℂ) + ρ k • z‖ = ρ k * ‖z‖ := fun k z => by
    rw [zero_add, norm_smul, Real.norm_of_nonneg (hρpos k).le]
  have hUD : ∀ k, U k ⊆ {w : ℂ | (0 : ℂ) + ρ k • w ∈ {z : ℂ | R k < ‖z‖ ∧ ‖z‖ < R' k}} := by
    intro k z hz
    show R k < ‖(0 : ℂ) + ρ k • z‖ ∧ ‖(0 : ℂ) + ρ k • z‖ < R' k
    rw [hnormρ]
    constructor
    · calc R k ≤ r k * ρ k := hrρ k
        _ < ‖z‖ * ρ k := mul_lt_mul_of_pos_right hz.1 (hρpos k)
        _ = ρ k * ‖z‖ := mul_comm _ _
    · calc ρ k * ‖z‖ = ‖z‖ * ρ k := mul_comm _ _
        _ < (r k)⁻¹ * ρ k := mul_lt_mul_of_pos_right hz.2 (hρpos k)
        _ ≤ R' k := hrρ' k
  have hvfe : ∀ k, IsFiniteEnergyCurve (Hs (κ k)) (Js (κ k)) (U k) (v k) := fun k =>
    lh_fe_mono _ _ (hUD k) _ (hres k).1
  have hvE : ∀ k, energy (Hs (κ k)) (U k) (v k) ≤ ENNReal.ofReal C := fun k => by
    refine le_trans ?_ (((hres k).2.2.2 _ subset_rfl
      (hAo k).measurableSet).1.le.trans (hEu k))
    exact iSup₂_mono fun φ _ => lintegral_mono_set (hUD k)
  have hvd : ∀ k, dlambdaEnergy (Hs (κ k)) (U k) (v k) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k => by
    refine le_trans ?_ (((hres k).2.2.2 _ subset_rfl
      (hAo k).measurableSet).2.le.trans (hdu k))
    exact lintegral_mono_set (hUD k)
  have hRρ : ∀ k, R k < ρ k := fun k =>
    lt_of_le_of_lt (hrρ k) (by
      have := hrlt1 k
      have := hρpos k
      nlinarith)
  have hρR' : ∀ k, ρ k < R' k := fun k => by
    refine lt_of_lt_of_le ?_ (hrρ' k)
    have h1 : 1 < (r k)⁻¹ := (one_lt_inv₀ (hrpos k)).2 (hrlt1 k)
    have := hρpos k
    nlinarith
  have hρ1 : ∀ k, (0 : ℂ) + ρ k • (1 : ℂ) = ((ρ k : ℝ) : ℂ) := fun k => by
    simp [Complex.real_smul]
  have ha1 : ∀ k, aCoord (Hs (κ k)) (v k 1) = 0 := by
    intro k
    have h1 := (hres k).2.1 1 (by
      show R k < ‖(0 : ℂ) + ρ k • (1 : ℂ)‖ ∧ ‖(0 : ℂ) + ρ k • (1 : ℂ)‖ < R' k
      rw [hnormρ, norm_one, mul_one]; exact ⟨hRρ k, hρR' k⟩)
    simp only [hv]
    rw [h1, hρ1, hc, Real.log_exp]
    ring
  obtain ⟨T₀, hT₀, hT₀P⟩ := exists_period_lower_bound H hH
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hWc : IsPreconnected {z : ℂ | z ≠ 0} := by
    have := (Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ) (by simp)
      (Set.countable_singleton (0 : ℂ))).isConnected.isPreconnected
    exact this
  obtain ⟨φ, hφ, w, hwfe, hEw, hdw', hvw⟩ := exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le_of_level_tendsto H hH
    (fun k => Hs (κ k)) (fun _ => hHs _) hHc J hJ (fun k => Js (κ k)) (fun _ => hJs _) hJc {z : ℂ | z ≠ 0} isOpen_ne hWc
    U hUo hUW v hvfe C (T₀ / 2) hvE (fun Q _ => (half_lt_self hT₀).trans_le (hT₀P Q)) (by
      filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hT₀))] with k hk
      exact (hvd k).trans (ENNReal.ofReal_le_ofReal hk.le)) 1 one_ne_zero 0
    (Eventually.of_forall fun k => by rw [ha1 k, abs_zero])
  have hφt := hφ.tendsto_atTop
  have hdw : dlambdaEnergy H {z | z ≠ 0} w = 0 := by
    have h1 : Tendsto (fun j => ENNReal.ofReal (1 / ((φ j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hδ.comp hφt)
    refine nonpos_iff_eq_zero.1 (hdw'.trans ?_)
    rw [← h1.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun j => hvd _)
  -- loops of the rescalings are loops of `u`
  have hloop_eq : ∀ k (s : ℝ), 0 < s → r k < s → s < (r k)⁻¹ →
      loopInS (Hs (κ k)) (v k) (ccwLoop s) = loopInS (Hs (κ k)) (u k) (ccwLoop (ρ k * s)) := by
    intro k s hs hrs hrs'
    funext t
    have hmem : ccwLoop s t ∈ U k := by
      show r k < ‖ccwLoop s t‖ ∧ ‖ccwLoop s t‖ < (r k)⁻¹
      rw [lh_ccw_norm s t hs]; exact ⟨hrs, hrs'⟩
    have hne : u k (0 + ρ k • ccwLoop s t) ≠ 0 := (hfe k).2.1 _ (hUD k hmem)
    simp only [loopInS, hv]
    rw [(proj_aCoord_smul_aux _ (hHs _) (c k) (hcpos k) _ hne).1]
    congr 2
    simp only [ccwLoop, zero_add, Complex.real_smul]
    push_cast
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((hrlim.comp hφt).eventually (gt_mem_nhds (half_pos one_pos))).and
      ((hrinv.comp hφt).eventually (eventually_gt_atTop (2 : ℝ))))
  have hNr : ∀ j, r (φ (j + N)) < 1 / 2 := fun j => (hN _ (Nat.le_add_left _ _)).1
  have hNr' : ∀ j, 2 < (r (φ (j + N)))⁻¹ := fun j => (hN _ (Nat.le_add_left _ _)).2
  set W : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} with hW
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWs : ∀ t, ccwLoop 1 t ∈ W := fun t => by
    show 1 / 2 < ‖ccwLoop 1 t‖ ∧ ‖ccwLoop 1 t‖ < 2
    rw [lh_ccw_norm 1 t one_pos]; norm_num
  have hW0 : W ⊆ {z : ℂ | z ≠ 0} := fun z hz =>
    norm_pos_iff.1 (lt_trans (by norm_num) hz.1)
  have hWU : ∀ j, W ⊆ U (φ (j + N)) := fun j z hz => ⟨(hNr j).trans hz.1, hz.2.trans (hNr' j)⟩
  have hsh : Tendsto (fun j => φ (j + N)) atTop atTop := hφt.comp (tendsto_add_atTop_nat N)
  obtain ⟨hun, hAlim⟩ := tendsto_loopAction_of_level_tendsto H hH (fun j => Hs (κ (φ (j + N)))) (fun _ => hHs _)
    (fun K hK hKc m u hu => hsh.eventually (hHc K hK hKc m u hu)) W hWo (fun j => v (φ (j + N))) w
    (fun j => ⟨(hvfe _).1.mono (hWU j), fun z hz => (hvfe _).2.1 z (hWU j hz)⟩)
    (hwfe.1.mono hW0) (fun z hz => hwfe.2.1 z (hW0 hz))
    (fun K hK hKc m' u hu => (tendsto_add_atTop_nat N).eventually (hvw K (hK.trans hW0) hKc m' u hu))
    (ccwLoop 1) (lh_ccw_contDiff 1) hWs
  have hl1 : ∀ j, loopInS (Hs (κ (φ (j + N)))) (v (φ (j + N))) (ccwLoop 1) =
      loopInS (Hs (κ (φ (j + N)))) (u (φ (j + N))) (ccwLoop (ρ (φ (j + N)))) := fun j => by
    rw [hloop_eq _ 1 one_pos (hrlt1 _) ((one_lt_inv₀ (hrpos _)).2 (hrlt1 _)), mul_one]
  have hact : η ≤ loopAction H w (ccwLoop 1) := by
    refine ge_of_tendsto' hAlim fun j => ?_
    have : loopAction (Hs (κ (φ (j + N)))) (v (φ (j + N))) (ccwLoop 1) =
        loopAction (Hs (κ (φ (j + N)))) (u (φ (j + N))) (ccwLoop (ρ (φ (j + N)))) := by
      simp only [loopAction, hl1 j]
    rw [this]
    exact hau _ _ (hRρ _) (hρR' _)
  obtain ⟨Q, hQT, c₀, hF₀⟩ := cs_limit H hH J hJ C η hη w hwfe hEw hdw hact
  have hper : ∀ j, Function.Periodic (loopInS (Hs (κ (φ (j + N)))) (v (φ (j + N))) (ccwLoop 1)) 1 := fun j t => by
    simp only [loopInS]
    rw [lh_ccw_periodic]
  have hper0 : Function.Periodic (loopInS H w (ccwLoop 1)) 1 := fun t => by
    simp only [loopInS]
    rw [lh_ccw_periodic]
  have huniv : ∀ m', TendstoUniformly
      (fun j => iteratedDeriv m' (loopInS (Hs (κ (φ (j + N)))) (v (φ (j + N))) (ccwLoop 1)))
      (iteratedDeriv m' (loopInS H w (ccwLoop 1))) atTop := fun m' =>
    tendstoUniformly_of_periodic_aux _ _ (fun j => periodic_iteratedDeriv_aux _ (hper j) m')
      (periodic_iteratedDeriv_aux _ hper0 m') (hun m')
  have hev : ∀ᶠ j in atTop, ∀ k' ∈ Finset.range (m + 1), ∀ t : ℝ,
      dist (iteratedDeriv k' (loopInS H w (ccwLoop 1)) t)
        (iteratedDeriv k' (loopInS (Hs (κ (φ (j + N)))) (v (φ (j + N))) (ccwLoop 1)) t) < ε := by
    rw [Filter.eventually_all_finset]
    exact fun k' _ => Metric.tendstoUniformly_iff.1 (huniv k') ε hε
  obtain ⟨j, hj⟩ := hev.exists
  obtain ⟨k', hk', t, ht⟩ := hfar (φ (j + N)) Q hQT c₀
  have hle := hj k' (Finset.mem_range.2 (Nat.lt_succ_of_le hk')) t
  rw [hl1 j, hF₀, dist_comm, dist_eq_norm] at hle
  exact absurd ht (not_lt.2 hle.le)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C η : ℝ) (hη : 0 < η) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ h > 0, ∀ᶠ k in atTop, ∀ (R R' : ℝ) (u : ℂ → V n), 0 < R →
      IsFiniteEnergyCurve (Hs k) (Js k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u →
      energy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal C →
      dlambdaEnergy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal δ →
      (∀ ρ : ℝ, R < ρ → ρ < R' → η ≤ loopAction (Hs k) u (ccwLoop ρ)) →
      ∀ ρ : ℝ, R * Real.exp (2 * π * h) ≤ ρ → ρ * Real.exp (2 * π * h) ≤ R' →
        ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∃ c : ℝ, ∀ i ≤ m, ∀ t : ℝ,
          ‖iteratedDeriv i (loopInS (Hs k) u (ccwLoop ρ)) t -
            iteratedDeriv i (fun t => Q.x (Q.T * t + c)) t‖ ≤ ε :=
  exists_loop_near_reebOrbit_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv C η hη m ε hε

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Long annuli of small `dλ`-energy for converging contact forms (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures. Given `C`, `η > 0`, `m` and `ε > 0`, there are
`δ, h > 0` such that for all large `k` the following holds: if a finite-energy curve for `(Hs k, Js k)` on an annulus
`{R < |z| < R'}` has energy at most `C`, `dλ`-energy at most `δ` and actions at least `η`, then on every circle
`|z| = ρ` with `R e^{2πh} ≤ ρ ≤ R' e^{-2πh}` its loop is `ε`-close in `C^m` to a parametrized periodic orbit of `H` of period at most `C`. -/
theorem exists_loop_near_reebOrbit_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C η : ℝ) (hη : 0 < η) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ h > 0, ∀ᶠ k in atTop, ∀ (R R' : ℝ) (u : ℂ → V n), 0 < R →
      IsFiniteEnergyCurve (Hs k) (Js k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u →
      energy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal C →
      dlambdaEnergy (Hs k) {z : ℂ | R < ‖z‖ ∧ ‖z‖ < R'} u ≤ ENNReal.ofReal δ →
      (∀ ρ : ℝ, R < ρ → ρ < R' → η ≤ loopAction (Hs k) u (ccwLoop ρ)) →
      ∀ ρ : ℝ, R * Real.exp (2 * π * h) ≤ ρ → ρ * Real.exp (2 * π * h) ≤ R' →
        ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∃ c : ℝ, ∀ i ≤ m, ∀ t : ℝ,
          ‖iteratedDeriv i (loopInS (Hs k) u (ccwLoop ρ)) t -
            iteratedDeriv i (fun t => Q.x (Q.T * t + c)) t‖ ≤ ε := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv C η hη m ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
