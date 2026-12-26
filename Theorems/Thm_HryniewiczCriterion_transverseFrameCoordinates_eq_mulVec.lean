import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Mathlib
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

private theorem CC_lin (h X Z₁ Z₂ : R4) (a b c : ℝ) :
    CC h (c • X + a • Z₁ + b • Z₂) = c • CC h X + a • CC h Z₁ + b • CC h Z₂ := by
  ext i; fin_cases i <;> simp [CC] <;> ring

private theorem CC_X (H : R4 → ℝ) (y : R4) : CC (gr H y) (hamiltonianVectorField H y) = 0 := by
  ext i; fin_cases i <;> simp [CC, gr, hamiltonianVectorField] <;> ring

/-- The change of frame. -/
private def MM (H : R4 → ℝ) (y : R4) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![CC (gr H y) (xiFrame1 H y) 0, CC (gr H y) (xiFrame2 H y) 0;
     CC (gr H y) (xiFrame1 H y) 1, CC (gr H y) (xiFrame2 H y) 1]

private theorem CC_eq (H : R4 → ℝ) (y w : R4) (hp : 0 < fderiv ℝ H y y) (hw : fderiv ℝ H y w = 0) :
    CC (gr H y) w = (MM H y).mulVec (xiCoords H y (reebProjection H y w)) := by
  conv_lhs => rw [decomp H y w hp hw]
  rw [CC_lin, CC_X, smul_zero, zero_add, coords_eq H y w hp]
  ext i; fin_cases i <;>
    simp [MM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem MM_vals (H : R4 → ℝ) (y : R4) (hp : 0 < fderiv ℝ H y y) :
    ∃ m a b i : ℝ, 0 < m ∧
      MM H y = !![m * (i - a * b / fderiv ℝ H y y), m * (fderiv ℝ H y y + a ^ 2 / fderiv ℝ H y y);
        m * (-fderiv ℝ H y y - b ^ 2 / fderiv ℝ H y y), m * (i + a * b / fderiv ℝ H y y)] := by
  have hy : y ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨hn, -⟩ := norm_facts y hy
  set h := gr H y with hh
  have h1 : fderiv ℝ H y (quatQ1 y) = -(CC h y 0) := by
    rw [fderiv_eq]; simp [quatQ1, CC, hh, gr]; ring
  have h2 : fderiv ℝ H y (quatQ2 y) = CC h y 1 := by
    rw [fderiv_eq]; simp [quatQ2, CC, hh, gr]; ring
  have h3 : CC h (quatQ1 y) 0 = fderiv ℝ H y y := by
    rw [fderiv_eq]; simp [quatQ1, CC, hh, gr]; ring
  have h4 : CC h (quatQ2 y) 1 = -fderiv ℝ H y y := by
    rw [fderiv_eq]; simp [quatQ2, CC, hh, gr]; ring
  have h5 : CC h (quatQ1 y) 1 = CC h (quatQ2 y) 0 := by
    simp [quatQ1, quatQ2, CC]; ring
  have hl : ∀ (m k : ℝ) (u v : R4) (j : Fin 2), CC h (m • (u - k • v)) j =
      m * (CC h u j - k * CC h v j) := by
    intro m k u v j; fin_cases j <;> simp [CC] <;> ring
  refine ⟨(euclidNorm y)⁻¹, CC h y 0, CC h y 1, CC h (quatQ2 y) 0, hn, ?_⟩
  simp only [MM, xiFrame1, xiFrame2, xiFrameRaw, ← hh, hl, h1, h2, h3, h4, h5]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> left <;> ring

private theorem MM_det (H : R4 → ℝ) (y : R4) (hp : 0 < fderiv ℝ H y y) : 0 < (MM H y).det := by
  obtain ⟨m, a, b, i, hm, he⟩ := MM_vals H y hp
  set p := fderiv ℝ H y y
  have : (MM H y).det = m ^ 2 * (i ^ 2 + p ^ 2 + a ^ 2 + b ^ 2) := by
    rw [he, Matrix.det_fin_two_of]; field_simp; ring
  rw [this]; positivity

private theorem MM_pos (H : R4 → ℝ) (y : R4) (hp : 0 < fderiv ℝ H y y) (β : ℝ) :
    0 < dotProduct (rotationVector (-(Real.pi / 2) + β)) ((MM H y).mulVec (rotationVector β)) := by
  obtain ⟨m, a, b, i, hm, he⟩ := MM_vals H y hp
  set p := fderiv ℝ H y y
  have hc := Real.sin_sq_add_cos_sq β
  have : dotProduct (rotationVector (-(Real.pi / 2) + β)) ((MM H y).mulVec (rotationVector β)) =
      m * (p + (a * Real.sin β - b * Real.cos β) ^ 2 / p) := by
    rw [he]
    have e1 : Real.cos (-(Real.pi / 2) + β) = Real.sin β := by
      rw [neg_add_eq_sub, Real.cos_sub_pi_div_two]
    have e2 : Real.sin (-(Real.pi / 2) + β) = -Real.cos β := by
      rw [neg_add_eq_sub, Real.sin_sub_pi_div_two]
    simp only [rotationVector, e1, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (m * p) * hc
  rw [this]; positivity

end BHCD

open BHCD

private theorem transverseFrameCoordinates_eq_mulVec_aux (H : R4 → ℝ) (hH : Differentiable ℝ H) (y : R4)
    (hy : 0 < fderiv ℝ H y y) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = (Matrix.of fun i j : Fin 2 => BirkhoffGlobalSection.transverseFrameCoordinates
      (BirkhoffGlobalSection.TangentialHessian.grad
        (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
      ![(![xiFrame1 H y, xiFrame2 H y] j) 1, (![xiFrame1 H y, xiFrame2 H y] j) 3,
        (![xiFrame1 H y, xiFrame2 H y] j) 0, (![xiFrame1 H y, xiFrame2 H y] j) 2] i)) :
    0 < M.det ∧
    (∀ β : ℝ, 0 < dotProduct (rotationVector (-(Real.pi / 2) + β))
      (M.mulVec (rotationVector β))) ∧
    ∀ w : R4, fderiv ℝ H y w = 0 →
      BirkhoffGlobalSection.transverseFrameCoordinates
        (BirkhoffGlobalSection.TangentialHessian.grad
          (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
        ![w 1, w 3, w 0, w 2] = M.mulVec (xiCoords H y (reebProjection H y w)) := by
  have hMM : M = MM H y := by
    rw [hM]
    simp only [← toR_apply, ← ofR_apply, tfc H hH]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hMM]
  refine ⟨MM_det H y hy, MM_pos H y hy, fun w hw => ?_⟩
  simp only [← toR_apply, ← ofR_apply, tfc H hH]
  exact CC_eq H y w hy hw

end

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hH : Differentiable ℝ H) (y : R4)
    (hy : 0 < fderiv ℝ H y y) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = (Matrix.of fun i j : Fin 2 => BirkhoffGlobalSection.transverseFrameCoordinates
      (BirkhoffGlobalSection.TangentialHessian.grad
        (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
      ![(![xiFrame1 H y, xiFrame2 H y] j) 1, (![xiFrame1 H y, xiFrame2 H y] j) 3,
        (![xiFrame1 H y, xiFrame2 H y] j) 0, (![xiFrame1 H y, xiFrame2 H y] j) 2] i)) :
    0 < M.det ∧
    (∀ β : ℝ, 0 < dotProduct (rotationVector (-(Real.pi / 2) + β))
      (M.mulVec (rotationVector β))) ∧
    ∀ w : R4, fderiv ℝ H y w = 0 →
      BirkhoffGlobalSection.transverseFrameCoordinates
        (BirkhoffGlobalSection.TangentialHessian.grad
          (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
        ![w 1, w 3, w 0, w 2] = M.mulVec (xiCoords H y (reebProjection H y w)) :=
  transverseFrameCoordinates_eq_mulVec_aux H hH y hy M hM

end

namespace HryniewiczCriterion

/-- Change of frame between the quaternionic frame of the gradient and the global frame `Z₁, Z₂` of the contact
structure, at a point `y` with `dH(y) y > 0`. On vectors tangent to the level of `H` the two systems of
transverse coordinates are related by a matrix `M` with positive determinant, whose columns are the first
coordinates of `Z₁, Z₂`, and `M` turns every vector by an angle within `π / 2` of `-π / 2`. Here
`(z₁, z₂, w₁, w₂) = (p₁, p₂, q₁, q₂)`. -/
theorem transverseFrameCoordinates_eq_mulVec (H : R4 → ℝ) (hH : Differentiable ℝ H) (y : R4)
    (hy : 0 < fderiv ℝ H y y) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = (Matrix.of fun i j : Fin 2 => BirkhoffGlobalSection.transverseFrameCoordinates
      (BirkhoffGlobalSection.TangentialHessian.grad
        (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
      ![(![xiFrame1 H y, xiFrame2 H y] j) 1, (![xiFrame1 H y, xiFrame2 H y] j) 3,
        (![xiFrame1 H y, xiFrame2 H y] j) 0, (![xiFrame1 H y, xiFrame2 H y] j) 2] i)) :
    0 < M.det ∧
    (∀ β : ℝ, 0 < dotProduct (rotationVector (-(Real.pi / 2) + β))
      (M.mulVec (rotationVector β))) ∧
    ∀ w : R4, fderiv ℝ H y w = 0 →
      BirkhoffGlobalSection.transverseFrameCoordinates
        (BirkhoffGlobalSection.TangentialHessian.grad
          (fun s : BirkhoffGlobalSection.Phase => H ![s 2, s 0, s 3, s 1]) ![y 1, y 3, y 0, y 2])
        ![w 1, w 3, w 0, w 2] = M.mulVec (xiCoords H y (reebProjection H y w)) := by
  first
  | exact _root_.solution H hH y hy M hM
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
