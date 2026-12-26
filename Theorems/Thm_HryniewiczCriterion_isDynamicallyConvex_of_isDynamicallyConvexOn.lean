import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Mathlib
import Theorems.Thm_HryniewiczCriterion_lt_of_mem_windingInterval_of_conj_of_pos
import Theorems.Thm_HryniewiczCriterion_czIndexOfPath_ge_three_iff
import Theorems.Thm_HryniewiczCriterion_windingInterval_narrow
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_mulVec_xiCoords
import Theorems.Thm_HryniewiczCriterion_linearizedFlow_omega0_of_isOpen
import Theorems.Thm_HryniewiczCriterion_linearizedFlow_solution_eq
import Theorems.Thm_HryniewiczCriterion_exists_continuous_polar_lift
import Theorems.Thm_HryniewiczCriterion_transverseFrameCoordinates_eq_mulVec
import Theorems.Thm_HryniewiczCriterion_omega0_frame_decomp

section




namespace HryniewiczCriterion

open scoped ContDiff
open BirkhoffGlobalSection (Phase transverseFrameCoordinates IsDynamicallyConvexOn)

noncomputable section

namespace BHCD

/-- `(z₁, z₂, w₁, w₂) ↦ (w₁, z₁, w₂, z₂)`. -/
private def toR : Phase →L[ℝ] R4 := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 3,
    ContinuousLinearMap.proj 1]

private def ofR : R4 →L[ℝ] Phase := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 3, ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 2]

private theorem toR_apply (s : Phase) : toR s = ![s 2, s 0, s 3, s 1] := by
  ext i; fin_cases i <;> rfl

private theorem ofR_apply (y : R4) : ofR y = ![y 1, y 3, y 0, y 2] := by
  ext i; fin_cases i <;> rfl

private theorem toR_ofR (y : R4) : toR (ofR y) = y := by
  ext i; fin_cases i <;> rfl

private theorem ofR_toR (y : Phase) : ofR (toR y) = y := by
  ext i; fin_cases i <;> rfl

private theorem fderiv_eq (H : R4 → ℝ) (y v : R4) :
    fderiv ℝ H y v = v 0 * partialDeriv H y 0 + v 1 * partialDeriv H y 1 + v 2 * partialDeriv H y 2
      + v 3 * partialDeriv H y 3 := by
  have h : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1
      + v 3 • (Pi.single 3 1 : R4) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, partialDeriv]

/-- Transverse coordinates of `w` against the gradient `h`. -/
private def CC (h w : R4) : Fin 2 → ℝ :=
  ![w 1 * h 3 - w 3 * h 1 - w 0 * h 2 + w 2 * h 0, -w 1 * h 2 + w 3 * h 0 - w 0 * h 3 + w 2 * h 1]

private def gr (H : R4 → ℝ) (y : R4) : R4 := fun i => partialDeriv H y i

private theorem pd (H : R4 → ℝ) (hH : Differentiable ℝ H) (s : Phase) :
    BirkhoffGlobalSection.TangentialHessian.grad (fun s => H (toR s)) s =
      ofR (gr H (toR s)) := by
  have h1 : fderiv ℝ (fun s => H (toR s)) s = (fderiv ℝ H (toR s)).comp toR :=
    ((hH (toR s)).hasFDerivAt.comp s toR.hasFDerivAt).fderiv
  ext i
  simp only [BirkhoffGlobalSection.TangentialHessian.grad, BirkhoffGlobalSection.partialDerivative,
    h1, ContinuousLinearMap.comp_apply]
  rw [fderiv_eq]
  fin_cases i <;> simp [toR_apply, ofR_apply, BirkhoffGlobalSection.coordinateVector, gr]

private theorem hvf (H : R4 → ℝ) (hH : Differentiable ℝ H) :
    BirkhoffGlobalSection.hamiltonianVectorField (fun s => H (toR s)) =
      fun s => ofR (hamiltonianVectorField H (toR s)) := by
  ext s i
  have h := fun i => congrFun (pd H hH s) i
  simp only [BirkhoffGlobalSection.TangentialHessian.grad] at h
  fin_cases i <;>
    simp [BirkhoffGlobalSection.hamiltonianVectorField, h, hamiltonianVectorField, ofR_apply, gr]

private theorem tfc (H : R4 → ℝ) (hH : Differentiable ℝ H) (y w : R4) :
    transverseFrameCoordinates
      (BirkhoffGlobalSection.TangentialHessian.grad (fun s => H (toR s)) (ofR y)) (ofR w) =
      CC (gr H y) w := by
  rw [pd H hH, toR_ofR]
  ext i
  fin_cases i <;>
    simp [transverseFrameCoordinates, BirkhoffGlobalSection.TangentialHessian.frame, CC, ofR_apply,
      BirkhoffGlobalSection.TangentialHessian.qI, BirkhoffGlobalSection.TangentialHessian.qJ,
      BirkhoffGlobalSection.TangentialHessian.qK, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

private theorem om_X (H : R4 → ℝ) (y v : R4) :
    omega0 v (hamiltonianVectorField H y) = fderiv ℝ H y v := by
  rw [fderiv_eq]; simp [omega0, hamiltonianVectorField]

private theorem X_om (H : R4 → ℝ) (y v : R4) :
    omega0 (hamiltonianVectorField H y) v = -fderiv ℝ H y v := by
  rw [fderiv_eq]; simp [omega0, hamiltonianVectorField]; ring

private theorem raw_dH (H : R4 → ℝ) (Q : R4 → R4) (y : R4) (hp : fderiv ℝ H y y ≠ 0) :
    fderiv ℝ H y (xiFrameRaw H Q y) = 0 := by
  simp only [xiFrameRaw, map_sub, map_smul, smul_eq_mul]; field_simp; ring

private theorem norm_facts (y : R4) (hy : y ≠ 0) :
    0 < (euclidNorm y)⁻¹ ∧
      (euclidNorm y)⁻¹ * (euclidNorm y)⁻¹ * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = 1 := by
  have hpos : 0 < dot4 y y := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) fun h => hy ?_
    ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (y i)).1 h.symm i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this
  have hs : 0 < euclidNorm y := Real.sqrt_pos.2 hpos
  refine ⟨inv_pos.2 hs, ?_⟩
  have h2 : euclidNorm y * euclidNorm y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    rw [euclidNorm, Real.mul_self_sqrt hpos.le]; simp only [dot4, Fin.sum_univ_four]; ring
  rw [← h2]; field_simp

private theorem om_smul_smul (a b : ℝ) (u v : R4) : omega0 (a • u) (b • v) = a * b * omega0 u v := by
  simp [omega0]; ring

private theorem zfacts (H : R4 → ℝ) (y : R4) (hp : 0 < fderiv ℝ H y y) :
    omega0 (xiFrame1 H y) (xiFrame2 H y) = 1 ∧ omega0 (xiFrame1 H y) y = 0 ∧
    omega0 (xiFrame2 H y) y = 0 ∧ fderiv ℝ H y (xiFrame1 H y) = 0 ∧
    fderiv ℝ H y (xiFrame2 H y) = 0 := by
  have hy : y ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨-, hn⟩ := norm_facts y hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [xiFrame1, xiFrame2, om_smul_smul, ← hn]
    congr 1
    simp only [xiFrameRaw, omega0, quatQ1, quatQ2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [xiFrame1, xiFrameRaw, omega0, quatQ1, quatQ2, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [xiFrame2, xiFrameRaw, omega0, quatQ1, quatQ2, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [xiFrame1, map_smul, raw_dH H _ y hp.ne', smul_zero]
  · rw [xiFrame2, map_smul, raw_dH H _ y hp.ne', smul_zero]

private theorem om_sub_smul (w X Z : R4) (k : ℝ) :
    omega0 (w - k • X) Z = omega0 w Z - k * omega0 X Z ∧
    omega0 Z (w - k • X) = omega0 Z w - k * omega0 Z X := by
  constructor <;> simp [omega0] <;> ring

private theorem coords_eq (H : R4 → ℝ) (y w : R4) (hp : 0 < fderiv ℝ H y y) :
    xiCoords H y (reebProjection H y w) =
      ![omega0 w (xiFrame2 H y), omega0 (xiFrame1 H y) w] := by
  obtain ⟨-, -, -, h1, h2⟩ := zfacts H y hp
  simp only [xiCoords, reebProjection]
  rw [(om_sub_smul _ _ _ _).1, (om_sub_smul _ _ _ _).2, X_om, om_X, h1, h2]
  simp

private theorem decomp (H : R4 → ℝ) (y w : R4) (hp : 0 < fderiv ℝ H y y) (hw : fderiv ℝ H y w = 0) :
    w = (omega0 y w / fderiv ℝ H y y) • hamiltonianVectorField H y +
      omega0 w (xiFrame2 H y) • xiFrame1 H y + omega0 (xiFrame1 H y) w • xiFrame2 H y := by
  obtain ⟨h12, h1a, h2a, h1, h2⟩ := zfacts H y hp
  have := omega0_frame_decomp y (hamiltonianVectorField H y) (xiFrame1 H y) (xiFrame2 H y)
    (fderiv ℝ H y y) (om_X H y y) hp.ne' h12 h1a (by rw [om_X, h1]) h2a (by rw [om_X, h2]) w
  rw [om_X, hw, zero_div, zero_smul, zero_add] at this
  exact this

/-- The change of frame. -/
private def MM (H : R4 → ℝ) (y : R4) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![CC (gr H y) (xiFrame1 H y) 0, CC (gr H y) (xiFrame2 H y) 0;
     CC (gr H y) (xiFrame1 H y) 1, CC (gr H y) (xiFrame2 H y) 1]

private theorem MM_facts (H : R4 → ℝ) (hH : Differentiable ℝ H) (y : R4) (hp : 0 < fderiv ℝ H y y) :
    0 < (MM H y).det ∧ (∀ β : ℝ, 0 < dotProduct (rotationVector (-(Real.pi / 2) + β))
      ((MM H y).mulVec (rotationVector β))) ∧ ∀ w : R4, fderiv ℝ H y w = 0 →
      CC (gr H y) w = (MM H y).mulVec (xiCoords H y (reebProjection H y w)) := by
  have h := transverseFrameCoordinates_eq_mulVec H hH y hp (MM H y) (by
    simp only [← toR_apply, ← ofR_apply, tfc H hH]
    ext i j; fin_cases i <;> fin_cases j <;> rfl)
  simp only [← toR_apply, ← ofR_apply, tfc H hH] at h
  exact h

private theorem diff_const (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, g t = n) : g 1 = g 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, hm⟩ := hn 0 h0
  obtain ⟨n, hn1⟩ := hn 1 h1
  by_contra hne
  rw [hm, hn1] at hne
  have hmn : m ≠ n := fun h => hne (by rw [h])
  have key : ((min m n : ℤ) : ℝ) + 1 / 2 ∈ g '' Set.Icc 0 1 := by
    have := isPreconnected_Icc.image g hg
    rcases lt_or_gt_of_ne hmn with h | h
    · refine this.Icc_subset ⟨0, h0, hm⟩ ⟨1, h1, hn1⟩ ?_
      rw [min_eq_left h.le]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      constructor <;> linarith
    · refine this.Icc_subset ⟨1, h1, hn1⟩ ⟨0, h0, hm⟩ ?_
      rw [min_eq_right h.le]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      constructor <;> linarith
  obtain ⟨t, ht, hgt⟩ := key
  obtain ⟨k, hk⟩ := hn t ht
  rw [hk] at hgt
  have h2 : (2 * k : ℤ) = 2 * (min m n) + 1 := by
    have : (2 * k : ℝ) = 2 * ((min m n : ℤ) : ℝ) + 1 := by linarith
    exact_mod_cast this
  omega

private theorem rot_eq {r r' a b : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r • rotationVector a = r' • rotationVector b) : ∃ n : ℤ, a - b = n * (2 * Real.pi) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [rotationVector, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have hrr : r = r' := by
    have : r ^ 2 = r' ^ 2 := by
      have e1 : r ^ 2 = (r * Real.cos a) ^ 2 + (r * Real.sin a) ^ 2 := by
        linear_combination (-r ^ 2) * ha
      have e2 : r' ^ 2 = (r' * Real.cos b) ^ 2 + (r' * Real.sin b) ^ 2 := by
        linear_combination (-r' ^ 2) * hb
      rw [e1, e2, h0, h1]
    nlinarith [sq_nonneg (r - r'), sq_nonneg (r + r')]
  subst hrr
  have hc := mul_left_cancel₀ hr.ne' h0
  have hs := mul_left_cancel₀ hr.ne' h1
  have : Real.cos (a - b) = 1 := by rw [Real.cos_sub, hc, hs]; linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 this
  exact ⟨n, hn.symm⟩

end BHCD

open BHCD

private theorem isDynamicallyConvex_of_isDynamicallyConvexOn_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (h : BirkhoffGlobalSection.IsDynamicallyConvexOn
      (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1])
      {s | H ![s 2, s 0, s 3, s 1] = 1}) :
    IsDynamicallyConvex H := by
  simp only [← toR_apply] at h
  intro P Y hY
  have hHs := hS.1
  have hHd : Differentiable ℝ H := hHs.differentiable (by simp)
  have hpos : ∀ t, 0 < fderiv ℝ H (P.x t) (P.x t) := fun t => hS.2.2 _ (P.trajectory.2 t)
  obtain ⟨hφs, hφd, hφ0⟩ := linearizedXiPath_isSymplecticPath H hS P Y hY
  obtain ⟨a, b, hab, hw, hwid⟩ := windingInterval_narrow _ hφs hφd hφ0
  rw [czIndexOfPath_ge_three_iff _ a b hab hw (by linarith)]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ H) := hHs.fderiv_right (by simp)
  have hpdc : ∀ i, ContDiff ℝ ∞ (fun y => partialDeriv H y i) := fun i =>
    hfd.clm_apply contDiff_const
  have hXs : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact (hpdc 1).neg
    · exact hpdc 0
    · exact (hpdc 3).neg
    · exact hpdc 2
  have hXd : Differentiable ℝ (hamiltonianVectorField H) := hXs.differentiable (by simp)
  have hxd := P.trajectory.1
  have hxc : Continuous P.x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (hY.2 t).continuousAt
  have hom := linearizedFlow_omega0_of_isOpen H Set.univ isOpen_univ hHs.contDiffOn P.x
    (fun _ => trivial) Y hY
  have hYX : ∀ t, hamiltonianVectorField H (P.x t) = Y t (hamiltonianVectorField H (P.x 0)) :=
    linearizedFlow_solution_eq H Set.univ isOpen_univ hHs.contDiffOn P.x
      (fun _ => trivial) Y hY (fun t => hamiltonianVectorField H (P.x t))
      (fun t => (hXd (P.x t)).hasFDerivAt.comp_hasDerivAt t (hxd t))
  have hdH : ∀ t w, fderiv ℝ H (P.x t) (Y t w) = fderiv ℝ H (P.x 0) w := by
    intro t w
    have := hom (hamiltonianVectorField H (P.x 0)) w t
    rw [← hYX t, X_om, X_om] at this
    linarith
  -- the transported solution
  have hsol : BirkhoffGlobalSection.IsPeriodicHamiltonianSolutionIn (fun s => H (toR s))
      {s | H (toR s) = 1} (fun t => ofR (P.x t)) P.T := by
    refine ⟨P.T_pos, fun t => ?_, fun t => ?_, ?_⟩
    · show H (toR (ofR (P.x t))) = 1
      rw [toR_ofR]; exact P.trajectory.2 t
    · rw [hvf H hHd]
      simp only [toR_ofR]
      exact ofR.hasFDerivAt.comp_hasDerivAt t (hxd t)
    · have := P.periodic 0
      rw [zero_add] at this
      simp only [this]
  have hwind := h _ _ hsol (fun t => ofR.comp ((Y t).comp toR)) (by
    ext1 v; simp [hY.1, ofR_toR]) (by
    intro t
    have h1 : fderiv ℝ (BirkhoffGlobalSection.hamiltonianVectorField (fun s => H (toR s)))
        (ofR (P.x t)) = ofR.comp ((fderiv ℝ (hamiltonianVectorField H) (P.x t)).comp toR) := by
      rw [hvf H hHd]
      have h2 : HasFDerivAt (hamiltonianVectorField H)
          (fderiv ℝ (hamiltonianVectorField H) (P.x t)) (toR (ofR (P.x t))) := by
        rw [toR_ofR]; exact (hXd _).hasFDerivAt
      exact (ofR.hasFDerivAt.comp _ (h2.comp _ toR.hasFDerivAt)).fderiv
    rw [h1]
    have h3 := ((hasDerivAt_const t ofR).clm_comp ((hY.2 t).clm_comp (hasDerivAt_const t toR)))
    convert h3 using 1
    ext1 v
    simp [toR_ofR])
  have hT := P.T_pos
  have hP1 : P.x (P.T * 1) = P.x (P.T * 0) := by
    have := P.periodic 0
    rw [zero_add] at this
    rw [mul_one, mul_zero, this]
  have hcx : Continuous fun t : ℝ => P.x (P.T * t) := hxc.comp (continuous_const.mul continuous_id)
  have hgrc : Continuous (gr H) := continuous_pi fun i => (hpdc i).continuous
  have hne : ∀ t, P.x t ≠ 0 := by
    intro t h0
    have := hpos t
    rw [h0] at this; simp at this
  have hCC : ∀ {u v : ℝ → R4}, Continuous u → Continuous v → Continuous fun t => CC (u t) (v t) := by
    intro u v hu hv
    have hu' := fun i => (continuous_apply i).comp hu
    have hv' := fun i => (continuous_apply i).comp hv
    simp only [Function.comp_def] at hu' hv'
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((((hv' 1).mul (hu' 3)).sub ((hv' 3).mul (hu' 1))).sub ((hv' 0).mul (hu' 2))).add
        ((hv' 2).mul (hu' 0))
    · exact ((((hv' 1).neg.mul (hu' 2)).add ((hv' 3).mul (hu' 0))).sub ((hv' 0).mul (hu' 3))).add
        ((hv' 2).mul (hu' 1))
  have hen : Continuous fun t : ℝ => (euclidNorm (P.x (P.T * t)))⁻¹ := by
    refine Continuous.inv₀ ?_ fun t => (inv_pos.1 (norm_facts _ (hne _)).1).ne'
    refine Real.continuous_sqrt.comp ?_
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp hcx).mul ((continuous_apply i).comp hcx)
  have hraw : ∀ Q : R4 → R4, Continuous Q →
      Continuous fun t : ℝ => (euclidNorm (P.x (P.T * t)))⁻¹ • xiFrameRaw H Q (P.x (P.T * t)) := by
    intro Q hQ
    have hQc := hQ.comp hcx
    have hf := hfd.continuous.comp hcx
    exact hen.smul (hQc.sub (((hf.clm_apply hQc).div (hf.clm_apply hcx)
      fun t => (hpos _).ne').smul hcx))
  have hQ1 : Continuous quatQ1 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 2).neg
    · exact continuous_apply 3
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg
  have hQ2 : Continuous quatQ2 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 3
    · exact continuous_apply 2
    · exact (continuous_apply 1).neg
    · exact (continuous_apply 0).neg
  have hMc : Continuous fun t : ℝ => MM H (P.x (P.T * t)) := by
    have h1 := hCC (hgrc.comp hcx) (hraw _ hQ2)
    have h2 := hCC (hgrc.comp hcx) (hraw _ hQ1)
    have g1 := fun i => (continuous_apply i).comp h1
    have g2 := fun i => (continuous_apply i).comp h2
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact g1 0
    · exact g2 0
    · exact g1 1
    · exact g2 1
  have hfin := lt_of_mem_windingInterval_of_conj_of_pos (linearizedXiPath H P Y)
    (fun t => MM H (P.x (P.T * t))) (-(Real.pi / 2)) hMc.continuousOn (by simp only [hP1])
    (fun t _ => (MM_facts H hHd _ (hpos _)).1) (fun t _ β => (MM_facts H hHd _ (hpos _)).2.1 β) 1 ?_
  · simpa using hfin
  rintro d ⟨s, -, η, ⟨hηc, hη0, hη⟩, rfl⟩
  have hx0 : P.x (P.T * 0) = P.x 0 := by rw [mul_zero]
  have hp0 := hpos 0
  have hM0u : IsUnit (MM H (P.x 0)).det := ((MM_facts H hHd _ hp0).1).ne'.isUnit
  set u₀ := ((MM H (P.x 0))⁻¹).mulVec (rotationVector s) with hu₀
  have hMu : (MM H (P.x 0)).mulVec u₀ = rotationVector s := by
    rw [hu₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM0u, Matrix.one_mulVec]
  have hrot0 : ∀ s : ℝ, rotationVector s ≠ 0 := by
    intro s hs
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    simp [rotationVector] at h0 h1
    have := Real.sin_sq_add_cos_sq s
    rw [h0, h1] at this; norm_num at this
  have hu₀0 : u₀ ≠ 0 := by
    intro h0; rw [h0, Matrix.mulVec_zero] at hMu; exact hrot0 s hMu.symm
  obtain ⟨h12, -, -, hd1, hd2⟩ := zfacts H _ hp0
  set w : R4 := u₀ 0 • xiFrame1 H (P.x 0) + u₀ 1 • xiFrame2 H (P.x 0) with hwdef
  have hdw : fderiv ℝ H (P.x 0) w = 0 := by
    rw [hwdef, map_add, map_smul, map_smul, hd1, hd2]; simp
  have hcw1 : omega0 w (xiFrame2 H (P.x 0)) = u₀ 0 := by
    have : omega0 w (xiFrame2 H (P.x 0)) =
        u₀ 0 * omega0 (xiFrame1 H (P.x 0)) (xiFrame2 H (P.x 0)) := by
      rw [hwdef]; simp only [omega0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, h12, mul_one]
  have hcw2 : omega0 (xiFrame1 H (P.x 0)) w = u₀ 1 := by
    have : omega0 (xiFrame1 H (P.x 0)) w =
        u₀ 1 * omega0 (xiFrame1 H (P.x 0)) (xiFrame2 H (P.x 0)) := by
      rw [hwdef]; simp only [omega0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, h12, mul_one]
  have hcw : xiCoords H (P.x 0) (reebProjection H (P.x 0) w) = u₀ := by
    rw [coords_eq H _ _ hp0, hcw1, hcw2]
    ext i; fin_cases i <;> rfl
  -- the frame coordinates of the solution
  let z : ℝ → Fin 2 → ℝ := fun t => CC (gr H (P.x t)) (Y t w)
  have hzc : Continuous z := hCC (hgrc.comp hxc) (hYc.clm_apply continuous_const)
  have hzt : ∀ t, z t = (MM H (P.x t)).mulVec
      (xiCoords H (P.x t) (reebProjection H (P.x t) (Y t w))) := fun t =>
    (MM_facts H hHd _ (hpos t)).2.2 _ (by rw [hdH, hdw])
  have hz0 : ∀ t, z t ≠ 0 := by
    intro t h0
    rw [hzt] at h0
    have h1 : xiCoords H (P.x t) (reebProjection H (P.x t) (Y t w)) = 0 := by
      have hu : IsUnit (MM H (P.x t)).det := ((MM_facts H hHd _ (hpos t)).1).ne'.isUnit
      have := congrArg ((MM H (P.x t))⁻¹).mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    rw [coords_eq H _ _ (hpos t)] at h1
    have e0 : omega0 (Y t w) (xiFrame2 H (P.x t)) = 0 := congrFun h1 0
    have e1 : omega0 (xiFrame1 H (P.x t)) (Y t w) = 0 := congrFun h1 1
    have h2 := decomp H _ (Y t w) (hpos t) (by rw [hdH, hdw])
    rw [e0, e1, zero_smul, zero_smul, add_zero, add_zero] at h2
    have key : ∀ v, fderiv ℝ H (P.x 0) v = 0 → omega0 w v = 0 := by
      intro v hv
      rw [← hom w v t, h2]
      have : ∀ (k : ℝ) (u v : R4), omega0 (k • u) v = k * omega0 u v := by
        intro k u v; simp [omega0]; ring
      rw [this, X_om, hdH, hv, neg_zero, mul_zero]
    have k1 := key _ hd2
    have k2 := key _ hd1
    have hanti : omega0 (xiFrame1 H (P.x 0)) w = -omega0 w (xiFrame1 H (P.x 0)) := by
      simp only [omega0]; ring
    apply hu₀0
    ext i; fin_cases i
    · exact hcw1.symm.trans k1
    · show u₀ 1 = 0
      rw [← hcw2, hanti, k2, neg_zero]
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_polar_lift z hzc hz0
  have hYtr : ∀ t v, (ofR.comp ((Y t).comp toR)) (ofR v) = ofR (Y t v) := by
    intro t v; simp [toR_ofR]
  have hbig := hwind (ofR w) (by
      have h1 : fderiv ℝ (fun s => H (toR s)) (ofR (P.x 0)) =
          (fderiv ℝ H (P.x 0)).comp toR := by
        have h2 : HasFDerivAt H (fderiv ℝ H (P.x 0)) (toR (ofR (P.x 0))) := by
          rw [toR_ofR]; exact (hHd _).hasFDerivAt
        exact (h2.comp _ toR.hasFDerivAt).fderiv
      rw [h1, ContinuousLinearMap.comp_apply, toR_ofR, hdw]) (by
      rw [tfc H hHd]
      have := hz0 0
      simp only [z, hY.1] at this
      exact this) θ hθc (by
      intro t
      obtain ⟨ρ, hρ, he⟩ := hθ t
      refine ⟨ρ, hρ, ?_⟩
      simp only [hYtr]
      rw [tfc H hHd]
      show z t = _
      rw [he]
      ext i; fin_cases i <;> simp [rotationVector])
  -- comparison of the two lifts
  have hconst := diff_const (fun τ => (η τ - θ (P.T * τ)) / (2 * Real.pi))
    ((hηc.sub (hθc.comp (continuous_const.mul continuous_id)).continuousOn).div_const _) (by
      intro τ hτ
      obtain ⟨r, hr, he⟩ := hη τ hτ
      obtain ⟨ρ, hρ, he'⟩ := hθ (P.T * τ)
      have h1 : z (P.T * τ) = r • rotationVector (η τ) := by
        rw [← he, hzt, ← linearizedXiPath_mulVec_xiCoords H hS P Y hY w hdw τ, hcw, hu₀]
        simp only [Matrix.mulVec_mulVec, hx0, Matrix.mul_assoc]
      obtain ⟨n, hn⟩ := rot_eq hr hρ (h1.symm.trans he')
      refine ⟨n, ?_⟩
      rw [hn]; field_simp)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [mul_one, mul_zero] at hconst
  have h3 : η 1 - θ P.T = η 0 - θ 0 := by
    field_simp at hconst
    linarith
  rw [Int.cast_one, lt_div_iff₀ h2pi]
  linarith

end

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (h : BirkhoffGlobalSection.IsDynamicallyConvexOn
      (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1])
      {s | H ![s 2, s 0, s 3, s 1] = 1}) :
    IsDynamicallyConvex H :=
  isDynamicallyConvex_of_isDynamicallyConvexOn_aux H hS h

end

namespace HryniewiczCriterion

/-- Two forms of dynamical convexity. Let `H` be a smooth function on `ℝ⁴`, in the coordinates
`(q₁, p₁, q₂, p₂)`, with strictly star-shaped level `{H = 1}`. Read `H` in the coordinates
`(z₁, z₂, w₁, w₂) = (p₁, p₂, q₁, q₂)`. If along every closed orbit on the level the linearized flow turns
every transverse vector by more than one full turn, measured in the quaternionic frame of the gradient,
then every periodic orbit on the level has Conley–Zehnder index at least `3` in the global frame of the
contact structure. -/
theorem isDynamicallyConvex_of_isDynamicallyConvexOn (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (h : BirkhoffGlobalSection.IsDynamicallyConvexOn
      (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1])
      {s | H ![s 2, s 0, s 3, s 1] = 1}) :
    IsDynamicallyConvex H := by
  first
  | exact _root_.solution H hS h
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
