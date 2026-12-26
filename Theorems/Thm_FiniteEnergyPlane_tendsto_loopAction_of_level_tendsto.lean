import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_proj_aCoord_of_level_tendsto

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
private theorem tendsto_loopAction_aux (F : ℕ → ℝ → V n) (F₀ : ℝ → V n) (hF0c : Continuous F₀)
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


private theorem l3_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem l3_proj (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) : ContDiffOn ℝ ∞ (proj H) {y : V n | y ≠ 0} :=
  fun y hy => (contDiffAt_aCoord_proj H hH y hy).2.contDiffWithinAt

private theorem tendsto_loopAction_of_level_tendsto_aux (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n) (w : ℂ → V n)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (hγW : ∀ t, γ t ∈ W) :
    (∀ m : ℕ, TendstoUniformlyOn (fun k => iteratedDeriv m (loopInS (Hs k) (v k) γ))
        (iteratedDeriv m (loopInS H w γ)) atTop (Set.Icc 0 1)) ∧
      Tendsto (fun k => loopAction (Hs k) (v k) γ) atTop (𝓝 (loopAction H w γ)) := by
  have hc1 := tendstoCInftyLocOn_comp (X := ℝ) (Y := ℂ) (Z := V n) isOpen_univ
    hW (fun _ => γ) γ v w (fun _ => hγ.contDiffOn)
    hγ.contDiffOn (fun j => (hv j).1) hw (fun _ t _ => hγW t) (fun t _ => hγW t)
    (l3_const γ _) hvw
  have hVγ : ∀ j, ContDiff ℝ ∞ (v j ∘ γ) := fun j => (hv j).1.comp_contDiff hγ hγW
  have hwγ : ContDiff ℝ ∞ (w ∘ γ) := hw.comp_contDiff hγ hγW
  have hc2 := tendstoCInftyLocOn_comp (X := ℝ) (Y := V n) (Z := V n) isOpen_univ
    (isOpen_ne : IsOpen {y : V n | y ≠ 0}) (fun j => v j ∘ γ) (w ∘ γ) (fun k => proj (Hs k)) (proj H)
    (fun j => (hVγ j).contDiffOn) hwγ.contDiffOn (fun k => l3_proj _ (hHs k)) (l3_proj H hH)
    (fun j t _ => (hv j).2 _ (hγW t)) (fun t _ => hw0 _ (hγW t)) hc1
    (tendstoCInftyLocOn_proj_aCoord_of_level_tendsto H hH Hs hHs hconv).1
  have hun : ∀ m : ℕ, TendstoUniformlyOn (fun k => iteratedDeriv m (loopInS (Hs k) (v k) γ))
        (iteratedDeriv m (loopInS H w γ)) atTop (Set.Icc 0 1) := fun m =>
    tendstoUniformlyOn_iteratedDeriv_aux _ _ hc2 m _ (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hsm : ∀ j, ContDiff ℝ ∞ (loopInS (Hs j) (v j) γ) := fun j =>
    (l3_proj _ (hHs j)).comp_contDiff (hVγ j) fun t => (hv j).2 _ (hγW t)
  have hsm0 : ContDiff ℝ ∞ (loopInS H w γ) := (l3_proj H hH).comp_contDiff hwγ fun t => hw0 _ (hγW t)
  exact ⟨hun, tendsto_loopAction_aux (fun j => loopInS (Hs j) (v j) γ)
      (loopInS H w γ) hsm0.continuous (hsm0.continuous_deriv (by simp))
      (fun j => ⟨(hsm j).continuous, (hsm j).continuous_deriv (by simp)⟩)
      (by simpa using hun 0) (by simpa [iteratedDeriv_one] using hun 1)⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n) (w : ℂ → V n)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (hγW : ∀ t, γ t ∈ W) :
    (∀ m : ℕ, TendstoUniformlyOn (fun k => iteratedDeriv m (loopInS (Hs k) (v k) γ))
        (iteratedDeriv m (loopInS H w γ)) atTop (Set.Icc 0 1)) ∧
      Tendsto (fun k => loopAction (Hs k) (v k) γ) atTop (𝓝 (loopAction H w γ)) :=
  tendsto_loopAction_of_level_tendsto_aux H hH Hs hHs hconv W hW v w hv hw hw0 hvw γ hγ hγW

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Loops and actions for converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`, with strictly star-shaped
levels, let `v k → w` in `C^∞_loc(W)` be smooth maps into `V n \ {0}`, and let `γ` be a smooth curve in `W`. Then the projected
curves `loopInS (Hs k) (v k) γ` converge to `loopInS H w γ` on `[0, 1]` with all derivatives, and their actions converge. -/
theorem tendsto_loopAction_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (v : ℕ → ℂ → V n) (w : ℂ → V n)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) W ∧ ∀ z ∈ W, v k z ≠ 0)
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : ∀ z ∈ W, w z ≠ 0)
    (hvw : JHolomorphic.TendstoCInftyLocOn v w W)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (hγW : ∀ t, γ t ∈ W) :
    (∀ m : ℕ, TendstoUniformlyOn (fun k => iteratedDeriv m (loopInS (Hs k) (v k) γ))
        (iteratedDeriv m (loopInS H w γ)) atTop (Set.Icc 0 1)) ∧
      Tendsto (fun k => loopAction (Hs k) (v k) γ) atTop (𝓝 (loopAction H w γ)) := by
  first
  | exact _root_.solution H hH Hs hHs hconv W hW v w hv hw hw0 hvw γ hγ hγW
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
