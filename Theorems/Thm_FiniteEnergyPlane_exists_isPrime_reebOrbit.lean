import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

section




namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4 hamiltonianVectorField)

private theorem obk_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

/-- `λ₀(X_H) = dH(x) x / 2`. -/
private theorem obk_liou_ham (H : V 1 → ℝ) (x : V 1) : liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  have h : fderiv ℝ H x x = ∑ k, x k * fderiv ℝ H x (Pi.single k 1) := by
    have hx : x = ∑ k, Pi.single k (x k) := (Finset.univ_sum_single x).symm
    refine (congrArg (fderiv ℝ H x) hx).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (Pi.single k (x k) : V 1) = x k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
    rw [map_smul, smul_eq_mul]
  rw [h, liouville, obk_omega]
  change _ = (∑ k : Fin 4, (x : Fin 4 → ℝ) k * fderiv ℝ H x (Pi.single k 1)) / 2
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  try ring

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def obkOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem obk_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    ofR4 (hamiltonianVectorField (fun z => H (ofR4 z)) x) = hamVF H (ofR4 x) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (obkOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x obkOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [ofR4, hamVF, j0, grad]

private theorem exists_isPrime_reebOrbit_aux (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀) (hP : P.IsPrime) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (P.x τ)) ∧
      Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (ofR4 (P.x τ)) (deriv (fun s => ofR4 (P.x s)) τ) := by
  intro H
  have hH : IsStrictlyStarShapedLevel H := (periodicOrbit_bridge H₀).1.2 hH₀
  set y : ℝ → V 1 := fun s => ofR4 (P.x s) with hy
  have hyd : ∀ s, HasDerivAt y (hamVF H (y s)) s := fun s => by
    have h1 := obkOf.hasFDerivAt.comp_hasDerivAt s (P.trajectory.1 s)
    exact h1.congr_deriv (obk_hvf H hH.1 (P.x s))
  have hymem : ∀ s, H (y s) = 1 := fun s => P.trajectory.2 s
  have hyper : ∀ s, y (s + P.T) = y s := fun s => congrArg ofR4 (P.periodic s)
  have hyC : Continuous y := continuous_iff_continuousAt.2 fun s => (hyd s).continuousAt
  let l : ℝ → ℝ := fun s => liouville (y s) (hamVF H (y s))
  have hl : Continuous l := by
    have : l = fun s => fderiv ℝ H (y s) (y s) / 2 := funext fun s => obk_liou_ham H _
    rw [this]
    exact (((hH.1.continuous_fderiv (by simp)).comp hyC).clm_apply hyC).div_const 2
  have hl0 : ∀ s, 0 < l s := fun s => by
    simp only [l]; rw [obk_liou_ham]; have := hH.2.2 _ (hymem s); linarith
  obtain ⟨τf, σ, QT, hQT, -, hσc, -, hσm, -, hστ, -, hσ0, -, hσp, hσd⟩ :=
    HryniewiczCriterion.exists_periodic_time_change l hl hl0 P.T P.T_pos
      (fun s => by simp only [l]; rw [hyper])
  have hxd : ∀ t, HasDerivAt (fun t => y (σ t)) (reeb H (y (σ t))) t := fun t =>
    (hyd (σ t)).scomp t (hσd t)
  have hQ : σ QT = P.T := by have := hσp 0; rwa [zero_add, hσ0, zero_add] at this
  let Q : ReebOrbit H :=
    { x := fun t => y (σ t)
      T := QT
      T_pos := hQT
      mem := fun t => hymem (σ t)
      hasDerivAt := hxd
      periodic := fun t => by simp only [hσp, hyper] }
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro t ht htT h
    have h1 : P.x (σ t) = P.x (σ 0) := congrArg toR4 h
    rw [hσ0] at h1
    refine hP (σ t) (by have := hσm ht; rwa [hσ0] at this) ?_ h1
    rw [← hQ]; exact hσm htT
  · ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨τf s, by change y (σ (τf s)) = _; rw [hστ]⟩
  · have h1 : ∀ τ, liouville (y τ) (deriv y τ) = l τ := fun τ => by rw [(hyd τ).deriv]
    change QT = ∫ τ in (0 : ℝ)..P.T, liouville (y τ) (deriv y τ)
    simp only [h1]
    have h2 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := QT) (g := l)
      (fun t _ => hσd t) ((hl.comp hσc).inv₀ fun t => (hl0 _).ne').continuousOn hl
    rw [hσ0, hQ] at h2
    rw [← h2]
    simp [mul_inv_cancel₀ (hl0 _).ne']

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀) (hP : P.IsPrime) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (P.x τ)) ∧
      Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (ofR4 (P.x τ)) (deriv (fun s => ofR4 (P.x s)) τ) :=
  FiniteEnergyPlane.exists_isPrime_reebOrbit_aux H₀ hH₀ P hP

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The case `n = 1` and `HryniewiczCriterion`, for prime orbits. Every prime periodic orbit `P` of `X_{H₀}` on a
strictly star-shaped level has, after `ofR4`, the same image as a prime periodic Reeb orbit, whose period is the action
of `P`. -/
theorem exists_isPrime_reebOrbit (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀) (hP : P.IsPrime) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (P.x τ)) ∧
      Q.T = ∫ τ in (0 : ℝ)..P.T, liouville (ofR4 (P.x τ)) (deriv (fun s => ofR4 (P.x s)) τ) := by
  first
  | exact _root_.solution H₀ hH₀ P hP
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
