import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Definitions.Def_HryniewiczCriterion_Basic
import Mathlib
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection

section




namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BHCC

private theorem Q2_smul (a : ℝ) (y : R4) : quatQ2 (a • y) = a • quatQ2 y := by
  ext i; fin_cases i <;> simp [quatQ2]

private theorem Q2_contDiff : ContDiff ℝ ∞ quatQ2 := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 2
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact (contDiff_apply ℝ ℝ 0).neg

private theorem dot_pos {y : R4} (hy : y ≠ 0) : 0 < dot4 y y := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) fun h => hy ?_
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (y i)).1 h.symm i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

private theorem nrm_pos {y : R4} (hy : y ≠ 0) : 0 < euclidNorm y := Real.sqrt_pos.2 (dot_pos hy)

private theorem nrm_smul {a : ℝ} (ha : 0 < a) (y : R4) : euclidNorm (a • y) = a * euclidNorm y := by
  have : dot4 (a • y) (a • y) = a ^ 2 * dot4 y y := by
    simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclidNorm, this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, euclidNorm]

private theorem nrm_contDiff {γ : ℝ → R4} (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ s, γ s ≠ 0) :
    ContDiff ℝ ∞ (fun s => euclidNorm (γ s)) := by
  have hdot : ContDiff ℝ ∞ (fun x : R4 => dot4 x x) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
  exact (hdot.comp hγ).sqrt fun s => (dot_pos (h0 s)).ne'

private theorem radialNormalize_smul {a : ℝ} (ha : 0 < a) (y : R4) :
    radialNormalize (a • y) = radialNormalize y := by
  rw [radialNormalize, nrm_smul ha, smul_smul, radialNormalize]
  congr 1; field_simp

private theorem eq_smul_radialNormalize {y : R4} (hy : y ≠ 0) : y = euclidNorm y • radialNormalize y := by
  rw [radialNormalize, smul_smul, mul_inv_cancel₀ (nrm_pos hy).ne', one_smul]

private theorem ne_zero_of_liou {y v : R4} (h : 0 < liouvilleForm y v) : y ≠ 0 := by
  rintro rfl; simp [liouvilleForm] at h

private theorem liou_calc (y v : R4) (a b c : ℝ) :
    liouvilleForm (a • y) (b • y + c • v) = a * c * liouvilleForm y v := by
  simp [liouvilleForm]; ring

end BHCC

open BHCC

private theorem linearIndependent_of_liouvilleForm_pos_aux {y v : R4} (h : 0 < liouvilleForm y v) {a b : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ ![y, v, a • quatQ2 y + b • y] := by
  have hy := dot_pos (ne_zero_of_liou h)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∀ j, g 0 * y j + g 1 * v j + g 2 * (a * quatQ2 y j + b * y j) = 0 := by
    intro j
    have := congrFun hg j
    simpa [Fin.sum_univ_three] using this
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  simp only [quatQ2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
  have hyy : dot4 y y = y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    simp [dot4, Fin.sum_univ_four]
  have g1 : g 1 = 0 := by
    have : g 1 * liouvilleForm y v = 0 := by
      simp only [liouvilleForm]
      linear_combination (y 0 / 2) * c1 - (y 1 / 2) * c0 + (y 2 / 2) * c3 - (y 3 / 2) * c2
    exact (mul_eq_zero.1 this).resolve_right h.ne'
  have g2 : g 2 = 0 := by
    rw [g1] at c0 c1 c2 c3
    have : g 2 * (a * dot4 y y) = 0 := by
      rw [hyy]
      linear_combination (y 3) * c0 + (y 2) * c1 - (y 1) * c2 - (y 0) * c3
    exact (mul_eq_zero.1 this).resolve_right (mul_pos ha hy).ne'
  have g0 : g 0 = 0 := by
    rw [g1, g2] at c0 c1 c2 c3
    have : g 0 * dot4 y y = 0 := by
      rw [hyy]
      linear_combination (y 0) * c0 + (y 1) * c1 + (y 2) * c2 + (y 3) * c3
    exact (mul_eq_zero.1 this).resolve_right hy.ne'
  intro i; fin_cases i
  · exact g0
  · exact g1
  · exact g2

end

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution {y v : R4} (h : 0 < liouvilleForm y v) {a b : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ ![y, v, a • quatQ2 y + b • y] :=
  linearIndependent_of_liouvilleForm_pos_aux h ha

end

namespace HryniewiczCriterion

/-- If `λ₀(y, v) > 0` and `a > 0`, then `y`, `v` and `a Q₂ y + b y` are linearly independent, where `Q₂` is the
quaternionic matrix used in the global frame of the contact structure. -/
theorem linearIndependent_of_liouvilleForm_pos {y v : R4} (h : 0 < liouvilleForm y v) {a b : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ ![y, v, a • quatQ2 y + b • y] := by
  first
  | exact _root_.solution h ha
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
