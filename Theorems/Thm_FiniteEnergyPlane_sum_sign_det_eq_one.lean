import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib.LinearAlgebra.Complex.Determinant
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind_re_mul_add_im_mul_of_det_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- At a zero with positive determinant the winding number along small circles is `1`. -/
private lemma ism_pos (V : ℂ → ℂ) (hV : ContDiff ℝ 1 V) (z₀ : ℂ) (h0 : V z₀ = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ)) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t => V (z₀ + ccwLoop ρ t)) 1 := by
  obtain ⟨r, hr, h⟩ := exists_hasLoopWind_re_mul_add_im_mul_of_det_pos V (fun _ => 1)
    (fun _ => Complex.I) z₀ 1 one_pos hV h0 hdet continuousOn_const continuousOn_const (by simp)
  refine ⟨r, hr, fun ρ hρ => ?_⟩
  simpa only [mul_one, Complex.re_add_im] using h ρ hρ

/-- Composition with complex conjugation changes the sign of the Jacobian determinant. -/
private lemma ism_det_conj (V : ℂ → ℂ) (hV : Differentiable ℝ V) (z₀ : ℂ) :
    LinearMap.det (fderiv ℝ (fun z => starRingEnd ℂ (V z)) z₀ : ℂ →ₗ[ℝ] ℂ) =
      -LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ) := by
  have h : fderiv ℝ (fun z => starRingEnd ℂ (V z)) z₀ =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ V z₀) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z₀ (hV z₀).hasFDerivAt).fderiv
  have h2 : (fderiv ℝ (fun z => starRingEnd ℂ (V z)) z₀ : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ) := by
    rw [h]; rfl
  rw [h2, LinearMap.det_comp, Complex.det_conjAe, neg_one_mul]

private theorem ism_main (V : ℂ → ℂ) (hV : ContDiff ℝ ∞ V)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (V z).re + z.im * (V z).im) (Z : Finset ℂ)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, V z = 0 ↔ z ∈ Z) (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∑ z ∈ Z, ((SignType.sign (LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1 := by
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by exact_mod_cast le_top)
  have hzero : ∀ z ∈ Z, V z = 0 := fun z hz => (hZ z (hZ' hz)).2 hz
  have hball : ∀ z ∈ Z, z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rcases (mem_closedBall.1 (hZ' hz)).lt_or_eq with h | h
    · exact mem_ball.2 h
    · have := hout z (mem_sphere.2 h)
      simp [hzero z hz] at this
  have hsum := hasLoopWind_ccwLoop_eq_sum V Z 0 1 one_pos hball hV.continuous.continuousOn
    (fun z hz h => hz.2 ((hZ z hz.1).1 h))
    (fun z => ((SignType.sign (LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ)) (by
      intro z hz
      rcases (hdet z hz).lt_or_gt with h | h
      · obtain ⟨r, hr, H⟩ := ism_pos (fun w => starRingEnd ℂ (V w))
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hV1) z (by simp [hzero z hz])
          (by rw [ism_det_conj V (hV1.differentiable (by norm_num))]; linarith)
        refine ⟨r, hr, fun ρ hρ => ?_⟩
        simpa [sign_neg h] using hasLoopWind_conj (H ρ hρ)
      · obtain ⟨r, hr, H⟩ := ism_pos V hV1 z (hzero z hz) h
        refine ⟨r, hr, fun ρ hρ => ?_⟩
        simpa [sign_pos h] using H ρ hρ)
  have hone : HasLoopWind (fun t => ccwLoop 1 t) 1 := by
    simpa using hasLoopWind_ccwLoop_pow 1
  have hbd : HasLoopWind (fun t => V (0 + ccwLoop 1 t)) 1 := by
    refine hasLoopWind_of_re_conj_mul_pos hone hsum.1 hsum.2.1 fun t => ?_
    have hs : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      unfold ccwLoop
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
    have := hout _ hs
    simpa [Complex.mul_re] using this
  exact hasLoopWind_unique hsum hbd

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (V : ℂ → ℂ) (hV : ContDiff ℝ ∞ V)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (V z).re + z.im * (V z).im) (Z : Finset ℂ)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, V z = 0 ↔ z ∈ Z) (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∑ z ∈ Z, ((SignType.sign (LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1 :=
  ism_main V hV hout Z hZ hZ' hdet

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), (3.1). A smooth vector field on the plane that points out of
the unit disk along the unit circle and whose zeros in the disk are nondegenerate has index sum `1`. -/
theorem sum_sign_det_eq_one (V : ℂ → ℂ) (hV : ContDiff ℝ ∞ V)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (V z).re + z.im * (V z).im) (Z : Finset ℂ)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, V z = 0 ↔ z ∈ Z) (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∑ z ∈ Z, ((SignType.sign (LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1 := by
  first
  | exact _root_.solution V hV hout Z hZ hZ' hdet
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
