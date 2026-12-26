import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.Thm_HryniewiczCriterion_exists_circle_param_of_image_eq
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x

section




namespace FiniteEnergyPlane

section TNBB

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4)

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


end TNBB

section TNBB3

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4 hamiltonianVectorField)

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


end TNBB3

section TNBE1

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4 Plane hamiltonianVectorField)

private lemma tnbs_degree (φ : ℝ → ℝ) (hφ : Continuous φ) (hm : StrictMono φ) (k : ℤ)
    (hper : ∀ s, φ (s + 1) = φ s + 2 * π * k)
    (hne : ∀ s, 0 < s → s < 1 → Complex.exp ((φ s : ℂ) * Complex.I) ≠
      Complex.exp ((φ 0 : ℂ) * Complex.I)) : k = 1 := by
  have h1 : φ 1 = φ 0 + 2 * π * k := by simpa using hper 0
  have h01 : φ 0 < φ 1 := hm one_pos
  have hk : 0 < k := by
    by_contra h
    push Not at h
    have : (k : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  by_contra hk1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo zero_le_one hφ.continuousOn
    (show φ 0 + 2 * π ∈ Set.Ioo (φ 0) (φ 1) by
      constructor <;> nlinarith [Real.pi_pos])
  refine hne s hs.1 hs.2 ?_
  rw [hs']
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `Plane → ℂ` as a continuous linear map. -/
private noncomputable def tnbsI : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

private lemma tnbsI_apply (p : Plane) : tnbsI p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [tnbsI]

private lemma tnbsI_inj : Function.Injective tnbsI := by
  intro p q h
  rw [tnbsI_apply, tnbsI_apply] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma tnbsI_normSq (p : Plane) : ‖tnbsI p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, tnbsI_apply, Complex.normSq_mk]; ring

private theorem tnb_liou_ham (H : V 1 → ℝ) (x : V 1) : liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  rw [tnb_liouville, tnbW_anti, tnbW_ham, neg_neg]

/-- A prime Reeb orbit as a prime Hamiltonian orbit. -/
private theorem tnbe_orbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) : ∃ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.IsPrime ∧
      Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)) ∧
      P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) := by
  let l : ℝ → ℝ := fun s => liouville (P.x s) (hamVF H (P.x s))
  have hxC : Continuous P.x := (ReebOrbit.contDiff_x H hH P).continuous
  have hl : Continuous l := by
    have : l = fun s => fderiv ℝ H (P.x s) (P.x s) / 2 := funext fun s => tnb_liou_ham H _
    rw [this]
    exact (((hH.1.continuous_fderiv (by simp)).comp hxC).clm_apply hxC).div_const 2
  have hl0 : ∀ s, 0 < l s := fun s => by
    simp only [l]; rw [tnb_liou_ham]; have := hH.2.2 _ (P.mem s); linarith
  obtain ⟨τf, σ, QT, hQT, -, hσc, -, hσm, -, hστ, -, hσ0, -, hσp, hσd⟩ :=
    HryniewiczCriterion.exists_periodic_time_change (fun s => (l s)⁻¹)
      (hl.inv₀ fun s => (hl0 s).ne') (fun s => inv_pos.2 (hl0 s)) P.T P.T_pos
      (fun s => by simp only [l]; rw [P.periodic])
  simp only [inv_inv] at hσd
  have hxd : ∀ t, HasDerivAt (fun t => P.x (σ t)) (hamVF H (P.x (σ t))) t := fun t => by
    refine ((P.hasDerivAt (σ t)).scomp t (hσd t)).congr_deriv ?_
    rw [reeb, smul_smul, mul_inv_cancel₀ (hl0 (σ t)).ne', one_smul]
  have hQ : σ QT = P.T := by have := hσp 0; rwa [zero_add, hσ0, zero_add] at this
  let R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)) :=
    { x := fun t => toR4 (P.x (σ t))
      T := QT
      T_pos := hQT
      trajectory := ⟨fun t => by
        rw [tnb_hvf H hH.1]
        exact tnbTo.hasFDerivAt.comp_hasDerivAt t (hxd t), fun t => P.mem (σ t)⟩
      periodic := fun t => by simp only [hσp, P.periodic] }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro t ht htT h
    have h1 : P.x (σ t) = P.x (σ 0) := congrArg ofR4 h
    rw [hσ0] at h1
    refine hP (σ t) (by have := hσm ht; rwa [hσ0] at this) ?_ h1
    rw [← hQ]; exact hσm htT
  · ext y; constructor
    · rintro ⟨s, rfl⟩
      exact ⟨τf s, by change P.x (σ (τf s)) = _; rw [hστ]⟩
    · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
  · have h1 : ∀ τ, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) = l (σ τ) := by
      intro τ
      change liouville (P.x (σ τ)) (deriv (fun t => P.x (σ t)) τ) = _
      rw [(hxd τ).deriv]
    simp only [h1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hσd t)
      ((hl.comp hσc).intervalIntegrable _ _)]
    change P.T = σ QT - σ 0
    rw [hQ, hσ0, sub_zero]

/-- The boundary of a spanning disk in Hamiltonian time. -/
private theorem tnbe_param (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (e : ℂ → V 1) (ρ : ℝ) (hsd : IsSpanningDisk H (Set.range P.x) e ρ) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (φ : ℝ → ℝ),
      Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)) ∧
      P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 1) = φ s + 2 * π) ∧
      ∀ s, e (Complex.exp ((φ s : ℂ) * Complex.I)) = ofR4 (R.x (R.T * s)) := by
  obtain ⟨R, hR, hrange, hact⟩ := tnbe_orbit H hH P hP
  have hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel (fun x => H (ofR4 x)) :=
    (periodicOrbit_bridge (fun x => H (ofR4 x))).1.1 hH
  obtain ⟨he, himg, hpos⟩ := hsd
  obtain ⟨heC, hρ1, hmaps, hinj, himm⟩ := id he
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  set E : Plane → R4 := fun p => toR4 (e (tnbsI p)) with hE
  have hEC : ContDiff ℝ ∞ E := tnbTo.contDiff.comp (heC.comp tnbsI.contDiff)
  have hEd : ∀ p v, fderiv ℝ E p v = toR4 (fderiv ℝ e (tnbsI p) (tnbsI v)) := by
    intro p v
    have h : HasFDerivAt E (tnbTo.comp ((fderiv ℝ e (tnbsI p)).comp tnbsI)) p :=
      tnbTo.hasFDerivAt.comp p
        ((heC.differentiable (by simp) (tnbsI p)).hasFDerivAt.comp p tnbsI.hasFDerivAt)
    rw [h.fderiv]; rfl
  have hto : Function.Injective toR4 := fun a b h => congrArg ofR4 h
  have hmem : ∀ p ∈ HryniewiczCriterion.closedUnitDisk, tnbsI p ∈ closedBall (0 : ℂ) 1 := by
    intro p hp
    have h1 : ‖tnbsI p‖ ^ 2 ≤ 1 := by rw [tnbsI_normSq]; exact hp
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (tnbsI p)]
  have hcirc : ∀ p, p ∈ HryniewiczCriterion.unitCircle ↔ ‖tnbsI p‖ = 1 := by
    intro p
    have h1 : p ∈ HryniewiczCriterion.unitCircle ↔ ‖tnbsI p‖ ^ 2 = 1 := by
      rw [tnbsI_normSq]; rfl
    rw [h1]
    constructor
    · intro h; nlinarith [norm_nonneg (tnbsI p)]
    · intro h; rw [h]; norm_num
  have hEemb : HryniewiczCriterion.IsSmoothDiskEmbedding E := by
    refine ⟨hEC, ?_, ?_⟩
    · intro p hp q hq h
      exact tnbsI_inj (hinj (hsub (hmem p hp)) (hsub (hmem q hq)) (hto h))
    · intro p hp v w h
      rw [hEd, hEd] at h
      exact tnbsI_inj (himm _ (hsub (hmem p hp)) (hto h))
  have hEbd : E '' HryniewiczCriterion.unitCircle = R.image := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : e (tnbsI p) ∈ e '' sphere 0 1 :=
        ⟨_, mem_sphere_zero_iff_norm.2 ((hcirc p).1 hp), rfl⟩
      rw [himg, hrange] at h1
      obtain ⟨τ, hτ⟩ := h1
      exact ⟨τ, congrArg toR4 hτ⟩
    · rintro ⟨τ, rfl⟩
      have h1 : ofR4 (R.x τ) ∈ e '' sphere 0 1 := by rw [himg, hrange]; exact ⟨τ, rfl⟩
      obtain ⟨z, hz, hz'⟩ := h1
      have hz2 : tnbsI ![z.re, z.im] = z := by rw [tnbsI_apply]; rfl
      refine ⟨![z.re, z.im], (hcirc _).2 (by rw [hz2]; exact mem_sphere_zero_iff_norm.1 hz), ?_⟩
      show toR4 (e (tnbsI ![z.re, z.im])) = R.x τ
      rw [hz2, hz']; rfl
  obtain ⟨u, huC, huper, hucirc, heu⟩ :=
    HryniewiczCriterion.exists_circle_param_of_image_eq (fun x => H (ofR4 x)) hH₀ R E hEemb hEbd
  -- the boundary parametrization in `ℂ`
  set c : ℝ → ℂ := fun s => tnbsI (u s) with hc
  have hcC : ContDiff ℝ ∞ c := tnbsI.contDiff.comp huC
  have hcper : ∀ s, c (s + 1) = c s := fun s => by simp only [hc, huper]
  have hcn : ∀ s, ‖c s‖ = 1 := fun s => (hcirc _).1 (hucirc s)
  have hcs : ∀ s, c s ∈ sphere (0 : ℂ) 1 := fun s => mem_sphere_zero_iff_norm.2 (hcn s)
  have hcb : ∀ s, c s ∈ ball (0 : ℂ) ρ := fun s => hsub (sphere_subset_closedBall (hcs s))
  have hec : ∀ s, e (c s) = ofR4 (R.x (R.T * s)) := fun s => congrArg ofR4 (heu s)
  obtain ⟨φ, kφ, hφC, hφper, hφpol, -⟩ := exists_contDiff_polar_of_periodic c hcC hcper
    (fun s h => by have := hcn s; rw [h] at this; simp at this)
  have hcφ : ∀ s, c s = Complex.exp ((φ s : ℂ) * Complex.I) := by
    intro s
    have := hφpol s
    rw [hcn] at this; simpa using this
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s =>
    (hφC.differentiable (by simp) s).hasDerivAt
  have hcd : ∀ s, HasDerivAt c (deriv φ s • (Complex.I * c s)) s := by
    intro s
    have h1 := ((hφd s).ofReal_comp.mul_const Complex.I).cexp
    have h2 : c = fun s => Complex.exp ((φ s : ℂ) * Complex.I) := funext hcφ
    rw [h2]
    refine h1.congr_deriv ?_
    simp only [Complex.real_smul]; ring
  have hvel : ∀ s, deriv φ s • fderiv ℝ e (c s) (Complex.I * c s) =
      R.T • hamVF H (ofR4 (R.x (R.T * s))) := by
    intro s
    have h1 : HasDerivAt (fun s => e (c s)) (deriv φ s • fderiv ℝ e (c s) (Complex.I * c s)) s := by
      have := (heC.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt s (hcd s)
      rwa [map_smul] at this
    have h2 : HasDerivAt (fun s => ofR4 (R.x (R.T * s)))
        (R.T • hamVF H (ofR4 (R.x (R.T * s)))) s := by
      have h3 : HasDerivAt (fun s : ℝ => R.T * s) R.T s := by
        simpa using (hasDerivAt_id s).const_mul R.T
      have h5 := tnbOf.hasFDerivAt.comp_hasDerivAt s ((R.trajectory.1 (R.T * s)).scomp s h3)
      rw [map_smul, tnb_hvf H hH.1] at h5
      exact h5
    rw [← funext hec] at h2
    exact h1.unique h2
  have hφ' : ∀ s, 0 < deriv φ s := by
    intro s
    have hb0 := hpos _ (hcs s)
    have h1 := congrArg (tnbW (e (c s))) (hvel s)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hec s, tnbW_anti _ (hamVF H _), tnbW_ham,
      neg_neg] at h1
    rw [tnb_liouville, hec s] at hb0
    have h2 := hH.2.2 _ (show H (ofR4 (R.x (R.T * s))) = 1 from R.trajectory.2 _)
    have h3 := mul_pos R.T_pos h2
    rw [← h1] at h3
    exact (mul_pos_iff_of_pos_right (by linarith)).1 h3
  have hkφ : kφ = 1 := by
    refine tnbs_degree φ hφC.continuous (strictMono_of_deriv_pos hφ') kφ hφper ?_
    intro s hs0 hs1 h
    rw [← hcφ, ← hcφ] at h
    have h1 : ofR4 (R.x (R.T * s)) = ofR4 (R.x (R.T * 0)) := by rw [← hec, ← hec, h]
    have h2 : R.x (R.T * s) = R.x 0 := by
      have := congrArg toR4 h1; rw [mul_zero] at this; exact this
    exact hR (R.T * s) (mul_pos R.T_pos hs0) (by nlinarith [R.T_pos]) h2
  refine ⟨R, φ, hrange, hact, hφC, hφ', fun s => ?_, fun s => ?_⟩
  · rw [hφper, hkφ]; simp
  · rw [← hcφ]; exact hec s


end TNBE1

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (e : ℂ → V 1) (ρ : ℝ) (hsd : IsSpanningDisk H (Set.range P.x) e ρ) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (φ : ℝ → ℝ),
      Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)) ∧
      P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 1) = φ s + 2 * π) ∧
      ∀ s, e (Complex.exp ((φ s : ℂ) * Complex.I)) = ofR4 (R.x (R.T * s)) :=
  tnbe_param H hH P hP e ρ hsd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The boundary circle of a spanning disk of a prime Reeb orbit, parametrized by a Hamiltonian orbit through a
smooth angle with positive derivative. -/
theorem exists_boundary_angle_hamiltonian_orbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (e : ℂ → V 1) (ρ : ℝ) (hsd : IsSpanningDisk H (Set.range P.x) e ρ) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (φ : ℝ → ℝ),
      Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)) ∧
      P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 1) = φ s + 2 * π) ∧
      ∀ s, e (Complex.exp ((φ s : ℂ) * Complex.I)) = ofR4 (R.x (R.T * s)) := by
  first
  | exact _root_.solution H hH P hP e ρ hsd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
