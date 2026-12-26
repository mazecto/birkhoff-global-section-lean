import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x

section




namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff NNReal Real
open HryniewiczCriterion (R4 hamiltonianVectorField)

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  let p : Fin (2 * (1 + 1)) → (V 1 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p 0).smulRight (p 1) - (p 1).smulRight (p 0) + (p 2).smulRight (p 3) - (p 3).smulRight (p 2)

private theorem tnb_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem tnbW_apply (u v : V 1) : tnbW u v = omega0 u v := by
  rw [tnb_omega]; simp [tnbW]

private theorem tnbW_anti (u v : V 1) : tnbW u v = -tnbW v u := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; ring

private theorem tnb_clm_apply (L : V 1 →L[ℝ] ℝ) (v : V 1) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V 1) = v k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

/-- `ω₀(X_H, v) = -dH(v)`. -/
private theorem tnbW_ham (H : V 1 → ℝ) (y v : V 1) : tnbW (hamVF H y) v = -fderiv ℝ H y v := by
  rw [tnbW_apply, tnb_omega, tnb_clm_apply]
  change _ = -∑ k : Fin 4, (v : Fin 4 → ℝ) k * fderiv ℝ H y (Pi.single k 1)
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  ring

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl


/-- `V 1 → R4` as a continuous linear map. -/
private noncomputable def tnbTo : V 1 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def tnbOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem tnb_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    hamiltonianVectorField (fun z => H (ofR4 z)) x = toR4 (hamVF H (ofR4 x)) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (tnbOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x tnbOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [toR4, hamVF, j0, grad]


private theorem tnb_liou_ham (H : V 1 → ℝ) (x : V 1) : liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  rw [tnb_liouville, tnbW_anti, tnbW_ham, neg_neg]

/-- Bootstrapping for autonomous equations. -/
private theorem tr_contDiff_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ n : ℕ, ContDiff ℝ n f → ContDiff ℝ n g) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt)
  | succ n ih =>
    have hd : deriv f = g := funext fun t => (hf t).deriv
    have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f) (n := (n : ℕ∞ω))
    push_cast
    refine h.2 ⟨fun t => (hf t).differentiableAt, by simp, ?_⟩
    rw [hd]; exact hg n ih

private theorem tr_contDiff_hvf {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x => HryniewiczCriterion.partialDeriv H x i := fun i =>
    (hH.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact (h 3).neg
  · exact h 2

private theorem tr_contDiff_orbit {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : HryniewiczCriterion.PeriodicOrbit H) :
    ContDiff ℝ ∞ P.x :=
  tr_contDiff_of_hasDerivAt P.trajectory.1 fun n hn => ((tr_contDiff_hvf hH).of_le (by exact_mod_cast le_top)).comp hn

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_periodicOrbit_time_change_of_reebOrbit_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ σ 0 = 0 ∧ (∀ t, σ (t + R.T) = σ t + Q.T) ∧
      (∀ t, ofR4 (R.x t) = Q.x (σ t)) ∧
      Q.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  let l : ℝ → ℝ := fun s => liouville (Q.x s) (hamVF H (Q.x s))
  have hxC : Continuous Q.x := (ReebOrbit.contDiff_x H hH Q).continuous
  have hl : Continuous l := by
    have : l = fun s => fderiv ℝ H (Q.x s) (Q.x s) / 2 := funext fun s => tnb_liou_ham H _
    rw [this]
    exact (((hH.1.continuous_fderiv (by simp)).comp hxC).clm_apply hxC).div_const 2
  have hl0 : ∀ s, 0 < l s := fun s => by
    simp only [l]; rw [tnb_liou_ham]; have := hH.2.2 _ (Q.mem s); linarith
  obtain ⟨τf, σ, QT, hQT, -, hσc, -, hσm, -, hστ, -, hσ0, -, hσp, hσd⟩ :=
    HryniewiczCriterion.exists_periodic_time_change (fun s => (l s)⁻¹)
      (hl.inv₀ fun s => (hl0 s).ne') (fun s => inv_pos.2 (hl0 s)) Q.T Q.T_pos
      (fun s => by simp only [l]; rw [Q.periodic])
  simp only [inv_inv] at hσd
  have hxd : ∀ t, HasDerivAt (fun t => Q.x (σ t)) (hamVF H (Q.x (σ t))) t := fun t => by
    refine ((Q.hasDerivAt (σ t)).scomp t (hσd t)).congr_deriv ?_
    rw [reeb, smul_smul, mul_inv_cancel₀ (hl0 (σ t)).ne', one_smul]
  have hQ : σ QT = Q.T := by have := hσp 0; rwa [zero_add, hσ0, zero_add] at this
  let R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)) :=
    { x := fun t => toR4 (Q.x (σ t))
      T := QT
      T_pos := hQT
      trajectory := ⟨fun t => by
        rw [tnb_hvf H hH.1]
        exact tnbTo.hasFDerivAt.comp_hasDerivAt t (hxd t), fun t => Q.mem (σ t)⟩
      periodic := fun t => by simp only [hσp, Q.periodic] }
  have hls : ContDiff ℝ ∞ l := by
    have h1 : l = fun s => fderiv ℝ H (Q.x s) (Q.x s) / 2 := funext fun s => tnb_liou_ham H _
    have hx := ReebOrbit.contDiff_x H hH Q
    rw [h1]
    exact (((hH.1.fderiv_right (m := ∞) le_rfl).comp hx).clm_apply hx).div_const 2
  refine ⟨R, σ, tr_contDiff_of_hasDerivAt hσd fun n hn => (hls.of_le (by exact_mod_cast le_top)).comp hn,
    fun t => by rw [(hσd t).deriv]; exact hl0 _, hσ0, hσp, fun t => rfl, ?_⟩
  · have h1 : ∀ τ, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) = l (σ τ) := by
      intro τ
      change liouville (Q.x (σ τ)) (deriv (fun t => Q.x (σ t)) τ) = _
      rw [(hxd τ).deriv]
    simp only [h1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hσd t)
      ((hl.comp hσc).intervalIntegrable _ _)]
    change Q.T = σ QT - σ 0
    rw [hQ, hσ0, sub_zero]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ σ 0 = 0 ∧ (∀ t, σ (t + R.T) = σ t + Q.T) ∧
      (∀ t, ofR4 (R.x t) = Q.x (σ t)) ∧
      Q.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) :=
  exists_periodicOrbit_time_change_of_reebOrbit_aux H hH Q

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A periodic Reeb orbit `Q` on a strictly star-shaped level of `ℝ⁴`, in the time of the Hamiltonian flow: `ofR4 (R.x t) = Q.x (σ t)`
for a periodic orbit `R` of `H ∘ ofR4` and a smooth `σ` with `σ' > 0` and `σ (t + R.T) = σ t + Q.T`. The action of `R` is `Q.T`. -/
theorem exists_periodicOrbit_time_change_of_reebOrbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ σ 0 = 0 ∧ (∀ t, σ (t + R.T) = σ t + Q.T) ∧
      (∀ t, ofR4 (R.x t) = Q.x (σ t)) ∧
      Q.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  first
  | exact _root_.solution H hH Q
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
