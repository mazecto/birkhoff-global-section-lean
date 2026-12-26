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
import Theorems.Thm_FiniteEnergyPlane_loopAction_cwLoop_eq_neg_ccwLoop
import Theorems.Thm_FiniteEnergyPlane_energyDensity_nonneg
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_families_finite
import Theorems.Thm_FiniteEnergyPlane_loopAction_add_ccwLoop_eq_dlambdaEnergy_of_closedBall_subset
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_eventually_subset
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.Thm_FiniteEnergyPlane_exists_bubble
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_bounded_off_finite_of_concentration
import Theorems.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf
import Theorems.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.Thm_FiniteEnergyPlane_isCompact_aCoord_slab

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
open scoped ContDiff ENNReal Real

/-- Real functions with locally bounded derivatives on a connected open set, normalized at one point,
are bounded on compact sets; everything only for large indices. -/
private theorem rx_bounded (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (b : ℕ → ℂ → ℝ) (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hb0 : ∀ᶠ k in atTop, b k z₀ = 0)
    (hgrad : ∀ Kc : Set ℂ, Kc ⊆ U → IsCompact Kc → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Kc,
      DifferentiableAt ℝ (b k) z ∧ ‖fderiv ℝ (b k) z‖ ≤ M)
    (Kc : Set ℂ) (hKc : Kc ⊆ U) (hKcc : IsCompact Kc) :
    ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Kc, |b k z| ≤ A := by
  have hloc : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z₁ ∈ ball z r,
      ∀ z₂ ∈ ball z r, |b k z₁ - b k z₂| ≤ M := by
    intro z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
    have hcb : closedBall z (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨M, hM⟩ := hgrad _ hcb (isCompact_closedBall _ _)
    refine ⟨r / 2, half_pos hr, ball_subset_closedBall.trans hcb, max M 0 * r, ?_⟩
    filter_upwards [hM] with k hM z₁ h₁ z₂ h₂
    have hmv := (convex_closedBall z (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (f := b k) (C := max M 0) (fun w hw => (hM w hw).1)
      (fun w hw => (hM w hw).2.trans (le_max_left _ _))
      (ball_subset_closedBall h₂) (ball_subset_closedBall h₁)
    rw [Real.norm_eq_abs] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    have h1 := mem_ball.1 h₁
    have h2 := mem_ball.1 h₂
    rw [← dist_eq_norm]
    have := dist_triangle_right z₁ z₂ z
    linarith
  have hstep : ∀ (r M : ℝ) (z z' : ℂ), (∀ᶠ k in atTop, |b k z' - b k z| ≤ M) →
      (∃ A : ℝ, ∀ᶠ k in atTop, |b k z| ≤ A) → ∃ A : ℝ, ∀ᶠ k in atTop, |b k z'| ≤ A := by
    rintro - M z z' hM ⟨A, hA⟩
    refine ⟨A + M, ?_⟩
    filter_upwards [hM, hA] with k h1 h2
    have h3 : |b k z'| ≤ |b k z' - b k z| + |b k z| := by
      simpa using abs_add_le (b k z' - b k z) (b k z)
    linarith
  set S : Set ℂ := {z | z ∈ U ∧ ∃ A : ℝ, ∀ᶠ k in atTop, |b k z| ≤ A} with hS
  set T : Set ℂ := {z | z ∈ U ∧ ¬ ∃ A : ℝ, ∀ᶠ k in atTop, |b k z| ≤ A} with hT
  have hSo : IsOpen S := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, hrU, M, hM⟩ := hloc z hz.1
    exact ⟨r, hr, fun z' hz' => ⟨hrU hz', hstep r M z z'
      (hM.mono fun k h => h z' hz' z (mem_ball_self hr)) hz.2⟩⟩
  have hTo : IsOpen T := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, hrU, M, hM⟩ := hloc z hz.1
    exact ⟨r, hr, fun z' hz' => ⟨hrU hz', fun h => hz.2 (hstep r M z' z
      (hM.mono fun k h => h z (mem_ball_self hr) z' hz') h)⟩⟩
  have hsub : U ⊆ S := by
    refine IsPreconnected.subset_left_of_subset_union hSo hTo ?_ ?_
      ⟨z₀, hz₀, hz₀, 0, hb0.mono fun k h => by simp [h]⟩ hUc
    · exact Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2
    · intro z hz
      by_cases h : ∃ A : ℝ, ∀ᶠ k in atTop, |b k z| ≤ A
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  refine IsCompact.induction_on (p := fun s => ∃ A : ℝ, ∀ᶠ k in atTop, ∀ z ∈ s, |b k z| ≤ A) hKcc
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨A, hA⟩
    exact ⟨A, hA.mono fun k h z hz => h z (hst hz)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨max A B, ?_⟩
    filter_upwards [hA, hB] with k hA hB z hz
    rcases hz with hz | hz
    · exact (hA z hz).trans (le_max_left _ _)
    · exact (hB z hz).trans (le_max_right _ _)
  · intro z hz
    obtain ⟨r, hr, hrU, M, hM⟩ := hloc z (hKc hz)
    obtain ⟨A, hA⟩ := (hsub (hKc hz)).2
    refine ⟨ball z r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), A + M, ?_⟩
    filter_upwards [hM, hA] with k hM hA z' hz'
    have h1 := hM z' hz' z (mem_ball_self hr)
    have h3 : |b k z'| ≤ |b k z' - b k z| + |b k z| := by
      simpa using abs_add_le (b k z' - b k z) (b k z)
    linarith

/-- Mass concentration at a blow-up point, for curves on growing disks. -/
private theorem rx_bubble {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (C γ : ℝ)
    (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (v k))
    (hE : ∀ k, energy H (ball 0 (R k)) (v k) ≤ ENNReal.ofReal C) (ζ : ℕ → ℂ) (z : ℂ)
    (hζ : Tendsto ζ atTop (𝓝 z))
    (hb : Tendsto (fun k => gradNorm H (v k) (ζ k)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∀ᶠ j in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball z δ ∩ ball 0 (R (φ j))) (v (φ j)) := by
  have hζb : ∀ᶠ k in atTop, ‖ζ k‖ < ‖z‖ + 1 :=
    hζ.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨σ, hσ, hσP⟩ := extraction_forall_of_eventually' (P := fun (j k : ℕ) =>
      (j : ℝ) + ‖z‖ + 1 < R k ∧ ‖ζ k‖ < ‖z‖ + 1)
    (fun j => eventually_atTop.1 ((hR.eventually (eventually_gt_atTop _)).and hζb))
  have hσt := hσ.tendsto_atTop
  set U : ℕ → Set ℂ := fun j => ball 0 ((j : ℝ) + ‖z‖ + 1) with hU
  have hUR : ∀ j, U j ⊆ ball 0 (R (σ j)) := fun j => ball_subset_ball (hσP j).1.le
  obtain ⟨φ, hφ, z', r, Q, hzz, hr, hr0, hballU, hQC, hlim⟩ := exists_bubble H hH J hJ ∅ U
    (fun _ => isOpen_ball)
    (fun a b hab => ball_subset_ball (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith))
    (fun _ _ _ => by simp)
    (by
      rw [Finset.coe_empty, Set.compl_empty]
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      refine Set.mem_iUnion.2 ⟨m, mem_ball_zero_iff.2 ?_⟩
      linarith [norm_nonneg z])
    (fun j => v (σ j)) (fun j => lh_fe_mono H J (hUR j) _ (hv _)) C
    (fun j => (iSup₂_mono fun _ _ => lintegral_mono_set (hUR j)).trans (hE _))
    (fun j => ζ (σ j))
    (fun j => mem_ball_zero_iff.2 (by
      have := (hσP j).2
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith))
    (hb.comp hσt) ⟨1, one_pos, fun _ γ hγ => by simp at hγ⟩
    (Or.inl ⟨‖z‖ + 1, fun j => (hσP j).2.le⟩)
  have hγQ : ENNReal.ofReal γ < ENNReal.ofReal Q.T :=
    (ENNReal.ofReal_lt_ofReal_iff Q.T_pos).2 (hγ₁ Q hQC)
  have hfr : ∃ᶠ j in atTop, ENNReal.ofReal γ <
      dlambdaEnergy H (ball (z' j) (r j)) (v (σ (φ j))) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le hγQ hlim)
  obtain ⟨θ, hθ, hθγ⟩ := extraction_of_frequently_atTop hfr
  refine ⟨fun j => σ (φ (θ j)), hσ.comp (hφ.comp hθ), fun δ hδ => ?_⟩
  have hz'z : Tendsto z' atTop (𝓝 z) := by
    have h1 : Tendsto (fun j => ζ (σ (φ j))) atTop (𝓝 z) := hζ.comp (hσt.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun j => ζ (σ (φ j)) - z' j) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hzz
    simpa using h1.sub h2
  have hsmall : ∀ᶠ j in atTop, ball (z' j) (r j) ⊆ ball z δ := by
    have e1 := (Metric.tendsto_nhds.1 hz'z) (δ / 2) (half_pos hδ)
    have e2 := hr0.eventually (gt_mem_nhds (half_pos hδ))
    filter_upwards [e1, e2] with j h1 h2
    refine ball_subset_ball' ?_
    linarith
  filter_upwards [hθ.tendsto_atTop.eventually hsmall] with j hj
  exact lt_of_lt_of_le (hθγ j)
    (lintegral_mono_set (Set.subset_inter hj ((hballU _).trans (hUR _))))

private theorem exists_subseq_tendstoCInftyLocOn_off_finite_of_ball_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (v : ℕ → ℂ → V n)
    (hv : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (v k))
    (hE : ∀ k, energy H (ball 0 (R k)) (v k) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (c : ℕ → ℝ) (w : ℂ → V n),
      (Γ.card : ℝ) * γ ≤ C ∧ IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧
      energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (v (φ k))) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ k in atTop, ENNReal.ofReal γ < dlambdaEnergy H (ball z δ) (v (φ k)) := by
  classical
  obtain ⟨hJalm, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  -- cut-off gradients
  set χ : ℕ → ℂ → ℝ := fun k z => max 0 (min 1 (R k - 1 - ‖z‖)) with hχ
  have hχ0 : ∀ k z, 0 ≤ χ k z := fun k z => le_max_left _ _
  have hχ1 : ∀ k z, χ k z ≤ 1 := fun k z => max_le zero_le_one (min_le_left _ _)
  have hχc : ∀ k, Continuous (χ k) := fun k => by simp only [hχ]; fun_prop
  have hgn : ∀ (u : ℂ → V n) z, 0 ≤ gradNorm H u z := fun u z => by unfold gradNorm; positivity
  set g : ℕ → ℂ → ℝ := fun k z => χ k z * gradNorm H (v k) z with hgdef
  set f : ℕ → ℂ → ℝ≥0∞ := fun k =>
    (ball (0 : ℂ) (R k)).indicator (fun z => ENNReal.ofReal (dlambdaDensity H (v k) z)) with hfdef
  have hfS : ∀ k (S : Set ℂ), ∫⁻ z in S, f k z = dlambdaEnergy H (S ∩ ball 0 (R k)) (v k) := by
    intro k S
    simp only [hfdef, dlambdaEnergy]
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      Set.inter_comm]
  have hasm : ∀ k, ContDiffOn ℝ ∞ (fun z => aCoord H (v k z)) (ball 0 (R k)) := fun k =>
    haCs.comp (hv k).1 (fun z hz => (hv k).2.1 z hz)
  have hpsm : ∀ k, ContDiffOn ℝ ∞ (fun z => proj H (v k z)) (ball 0 (R k)) := fun k =>
    hprojs.comp (hv k).1 (fun z hz => (hv k).2.1 z hz)
  have hg : ∀ k, Continuous (g k) := by
    intro k
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : ‖z‖ < R k
    · have hzb : z ∈ ball (0 : ℂ) (R k) := mem_ball_zero_iff.2 hz
      have h1 := ((hasm k).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds hzb)
      have h2 := ((hpsm k).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds hzb)
      exact (hχc k).continuousAt.mul (h1.norm.add h2.norm)
    · have hev : g k =ᶠ[𝓝 z] fun _ => 0 := by
        have : ∀ᶠ y in 𝓝 z, R k - 1 < ‖y‖ :=
          continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
        filter_upwards [this] with y hy
        have h0 : χ k y = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
        simp only [hgdef, h0, zero_mul]
      exact continuousAt_const.congr hev.symm
  have hT : ∀ k, ∫⁻ z, f k z ≤ ENNReal.ofReal C := fun k => by
    have h := hfS k Set.univ
    rw [Measure.restrict_univ, Set.univ_inter] at h
    rw [h]
    exact (rl_dlambda_le H hH J hJ _ isOpen_ball _ (hv k) _ subset_rfl).trans (hE k)
  have hQ : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (ζ : ℕ → ℂ) (z : ℂ), Tendsto ζ atTop (𝓝 z) →
      Tendsto (fun k => g (ψ k) (ζ k)) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < ∫⁻ w in ball z δ, f (ψ (φ j)) w := by
    intro ψ hψ ζ z hζ hb
    obtain ⟨φ, hφ, h⟩ := rx_bubble H hH J hJ C γ hγ₁ (fun k => R (ψ k)) (hR.comp hψ.tendsto_atTop)
      (fun k => v (ψ k)) (fun k => hv _) (fun k => hE _) ζ z hζ
      (tendsto_atTop_mono (fun k => mul_le_of_le_one_left (hgn _ _) (hχ1 _ _)) hb)
    refine ⟨φ, hφ, fun δ hδ => (h δ hδ).mono fun j hj => ?_⟩
    rw [hfS]; exact hj
  obtain ⟨φ, hφ, Γ, hcard, hbd, hpts⟩ :=
    exists_subseq_bounded_off_finite_of_concentration g hg f C γ hγ hC hT hQ
  have hRφ : Tendsto (fun k => R (φ k)) atTop atTop := hR.comp hφ.tendsto_atTop
  set U : Set ℂ := (↑Γ)ᶜ with hUdef
  have hUo : IsOpen U := Γ.finite_toSet.isClosed.isOpen_compl
  have hUc : IsPreconnected U :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank (by simp)
      Γ.countable_toSet).isConnected.isPreconnected
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset Γ
  have hpU : p ∈ U := fun h => hp (Finset.mem_coe.1 h)
  set c : ℕ → ℝ := fun k => -aCoord H (v (φ k) p) with hc
  set sv : ℕ → ℂ → V n := fun k => shiftA (c k) (v (φ k)) with hsv
  have hsm := fun k => lh_smul H hH J hJ (ball 0 (R (φ k))) isOpen_ball (v (φ k)) (hv _)
    (Real.exp (2 * c k)) (Real.exp_pos _)
  have hin : ∀ Kc : Set ℂ, IsCompact Kc → ∀ᶠ k in atTop, ∀ z ∈ Kc, ‖z‖ < R (φ k) - 2 := by
    intro Kc hKc
    obtain ⟨B, hB⟩ := hKc.isBounded.exists_norm_le
    filter_upwards [hRφ.eventually (eventually_gt_atTop (B + 2))] with k hk z hz
    linarith [hB z hz]
  have hgrad : ∀ Kc : Set ℂ, Kc ⊆ U → IsCompact Kc → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Kc,
      z ∈ ball (0 : ℂ) (R (φ k)) ∧ gradNorm H (sv k) z ≤ M := by
    intro Kc hKc hKcc
    obtain ⟨M, hM⟩ := hbd Kc hKc hKcc
    refine ⟨M, ?_⟩
    filter_upwards [hin Kc hKcc] with k hk z hz
    have hzR := hk z hz
    have hzb : z ∈ ball (0 : ℂ) (R (φ k)) := mem_ball_zero_iff.2 (by linarith)
    refine ⟨hzb, ?_⟩
    have h1 := hM k z hz
    have hone : χ (φ k) z = 1 := by
      simp only [hχ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp only [hgdef, hone, one_mul] at h1
    exact ((hsm k).2.2.2.1 z hzb).le.trans h1
  have hdiffv : ∀ k, ∀ z ∈ ball (0 : ℂ) (R (φ k)), DifferentiableAt ℝ (sv k) z := fun k z hz =>
    (((hsm k).1.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hAbd := rx_bounded U hUo hUc (fun k z => aCoord H (sv k z)) p hpU
    (by
      filter_upwards [hin {p} isCompact_singleton] with k hk
      have hpb : p ∈ ball (0 : ℂ) (R (φ k)) :=
        mem_ball_zero_iff.2 (by linarith [hk p rfl])
      have h1 := (hsm k).2.2.1 p hpb
      rw [Real.log_exp] at h1
      show aCoord H (Real.exp (2 * c k) • v (φ k) p) = 0
      rw [h1, hc]; ring)
    (fun Kc hKc hKcc => by
      obtain ⟨M, hM⟩ := hgrad Kc hKc hKcc
      refine ⟨M, hM.mono fun k hk z hz => ?_⟩
      obtain ⟨hzb, h1⟩ := hk z hz
      have h2 : ContDiffOn ℝ ∞ (fun z => aCoord H (sv k z)) (ball 0 (R (φ k))) :=
        haCs.comp (hsm k).1.1 (fun z hz => (hsm k).1.2.1 z hz)
      refine ⟨((h2 z hzb).contDiffAt (isOpen_ball.mem_nhds hzb)).differentiableAt (by simp), ?_⟩
      refine le_trans ?_ h1
      unfold gradNorm
      linarith [norm_nonneg (fderiv ℝ (fun z => proj H (sv k z)) z)])
  obtain ⟨ψ, hψ, w, hwsm, hwhol, hwmaps, hconv⟩ :=
    exists_subseq_tendstoCInftyLocOn_of_eventually_subset (Jtilde H J) {y | y ≠ 0} hJalm U hUo
      (fun k => ball 0 (R (φ k)))
      (fun Kc _ hKcc => (hin Kc hKcc).mono fun k hk z hz =>
        mem_ball_zero_iff.2 (by linarith [hk z hz]))
      sv (fun k => (hsm k).1.1) (fun k => (hsm k).1.2.2.1)
      (fun Kc hKc hKcc => by
        obtain ⟨A, hA⟩ := hAbd Kc hKc hKcc
        obtain ⟨M₀, hM₀⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
        obtain ⟨M₁, hM₁⟩ := hgrad Kc hKc hKcc
        refine ⟨{y | y ≠ 0 ∧ |aCoord H y| ≤ A}, isCompact_aCoord_slab H hH J hJ A, fun y hy => hy.1,
          |M₀| * max M₁ 0, ?_⟩
        filter_upwards [hA, hM₁] with k hA hM₁ z hz
        obtain ⟨hzb, hg1⟩ := hM₁ z hz
        have hne := (hsm k).1.2.1 z hzb
        refine ⟨⟨hne, hA z hz⟩, ?_⟩
        calc ‖fderiv ℝ (sv k) z‖ ≤ M₀ * gradNorm H (sv k) z :=
              hM₀ (sv k) z (hdiffv k z hzb) hne (hA z hz)
          _ ≤ |M₀| * gradNorm H (sv k) z := mul_le_mul_of_nonneg_right (le_abs_self _) (hgn _ _)
          _ ≤ |M₀| * max M₁ 0 :=
            mul_le_mul_of_nonneg_left (hg1.trans (le_max_left _ _)) (abs_nonneg _))
  -- the energy bound
  have hEw : energy H U w ≤ ENNReal.ofReal C := by
    refine iSup₂_le fun F hF => ?_
    set W : ℕ → Set ℂ := fun N => U ∩ ball 0 N with hW
    have hWN : ∀ N, ∫⁻ z in W N, ENNReal.ofReal (energyDensity H F w z) ≤ ENNReal.ofReal C := by
      intro N
      have hWR : ∀ᶠ j in atTop, W N ⊆ ball 0 (R (φ (ψ j))) := by
        filter_upwards [(hRφ.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop (N : ℝ))]
          with j hj
        exact Set.inter_subset_right.trans (ball_subset_ball (le_of_lt hj))
      have hlim := lintegral_energyDensity_le_liminf H hH J hJ (W N) (hUo.inter isOpen_ball)
        (fun j => sv (ψ j)) w
        (hWR.mono fun j hj => ⟨((hsm (ψ j)).1.1.mono hj).of_le (by exact_mod_cast le_top),
          fun z hz => (hsm (ψ j)).1.2.1 z (hj hz)⟩)
        ((hwsm.mono Set.inter_subset_left).of_le (by exact_mod_cast le_top))
        (fun z hz => hwmaps hz.1)
        (fun z hz => lh_conv_pointwise hconv hz.1) F (hF.1.of_le (by exact_mod_cast le_top))
      refine hlim.trans (liminf_le_of_frequently_le' (hWR.mono fun j hj => ?_).frequently)
      calc ∫⁻ z in W N, ENNReal.ofReal (energyDensity H F (sv (ψ j)) z)
          ≤ ∫⁻ z in ball 0 (R (φ (ψ j))), ENNReal.ofReal (energyDensity H F (sv (ψ j)) z) :=
            lintegral_mono_set hj
        _ ≤ energy H (ball 0 (R (φ (ψ j)))) (sv (ψ j)) := le_iSup₂_of_le F hF le_rfl
        _ = energy H (ball 0 (R (φ (ψ j)))) (v (φ (ψ j))) := (hsm (ψ j)).2.2.2.2.1
        _ ≤ ENNReal.ofReal C := hE _
    have hUW : U = ⋃ N, W N := by
      ext z
      simp only [hW, Set.mem_iUnion, Set.mem_inter_iff, mem_ball_zero_iff]
      constructor
      · intro hz
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        exact ⟨N, hz, hN⟩
      · rintro ⟨N, hz, -⟩; exact hz
    have hdir : Directed (· ⊆ ·) W := by
      refine Monotone.directed_le fun a b hab => ?_
      exact Set.inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hab))
    rw [hUW, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le hWN
  refine ⟨fun k => φ (ψ k), hφ.comp hψ, Γ, fun k => c (ψ k), w, hcard,
    ⟨hwsm, hwmaps, hwhol, lt_of_le_of_lt hEw ENNReal.ofReal_lt_top⟩, hEw, hconv, ?_⟩
  intro z hz δ hδ
  filter_upwards [hψ.tendsto_atTop.eventually ((hpts z hz).2 δ hδ)] with k hk
  refine hk.trans_le ?_
  rw [hfS]
  exact lintegral_mono_set Set.inter_subset_left

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (v : ℕ → ℂ → V n)
    (hv : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (v k))
    (hE : ∀ k, energy H (ball 0 (R k)) (v k) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (c : ℕ → ℝ) (w : ℂ → V n),
      (Γ.card : ℝ) * γ ≤ C ∧ IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧
      energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (v (φ k))) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ k in atTop, ENNReal.ofReal γ < dlambdaEnergy H (ball z δ) (v (φ k)) :=
  FiniteEnergyPlane.exists_subseq_tendstoCInftyLocOn_off_finite_of_ball_aux H hH J hJ C γ hC hγ hγ₁ R hR v hv hE

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of curves on growing disks away from finitely many points. Let `v_k` be finite-energy
`J̃`-holomorphic curves on `{|z| < R_k}`, `R_k → ∞`, with Hofer energy at most `C`, and let `γ > 0` be smaller than
every period at most `C` of a periodic Reeb orbit. Then there are a subsequence, a finite set `Γ ⊆ ℂ` with
`#Γ · γ ≤ C`, and shifts `c_k ∈ ℝ` such that `c_k · v_k` converge in `C^∞_loc(ℂ \ Γ)` to a finite-energy
`J̃`-holomorphic curve `w` on `ℂ \ Γ` with `E(w) ≤ C`, and every disk about a point of `Γ` eventually carries
`dλ`-energy greater than `γ`. -/
theorem exists_subseq_tendstoCInftyLocOn_off_finite_of_ball {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (v : ℕ → ℂ → V n)
    (hv : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (v k))
    (hE : ∀ k, energy H (ball 0 (R k)) (v k) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (c : ℕ → ℝ) (w : ℂ → V n),
      (Γ.card : ℝ) * γ ≤ C ∧ IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧
      energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (v (φ k))) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ k in atTop, ENNReal.ofReal γ < dlambdaEnergy H (ball z δ) (v (φ k)) := by
  first
  | exact _root_.solution H hH J hJ C γ hC hγ hγ₁ R hR v hv hE
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
