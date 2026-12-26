import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

section


open MeasureTheory
open scoped ContDiff

/-- **A weak directional derivative of a `C¹` map is the classical one.** Let `u` be `C¹` on an open
subset `S` of a finite-dimensional real normed space `E`, let `v ∈ E`, and let `h` be locally integrable
on `S` with `∫ (∂_v φ) u = - ∫ φ h` for all real test functions `φ` with compact support in `S`. Then
`Du(x) v = h x` for almost every `x ∈ S`. -/
private theorem solution {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {S : Set E} (hS : IsOpen S)
    {u h : E → G} (hu : ContDiffOn ℝ 1 u S) (v : E) (hh : LocallyIntegrableOn h S μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ x, fderiv ℝ φ x v • u x ∂μ = -∫ x, φ x • h x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ S → fderiv ℝ u x v = h x := by
  have hdu : ContinuousOn (fun x => fderiv ℝ u x v) S :=
    (hu.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hz := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
    (f := fun x => fderiv ℝ u x v - h x) ((hdu.locallyIntegrableOn hS.measurableSet).sub hh) ?_
  · filter_upwards [hz] with x hx hxS using sub_eq_zero.1 (hx hxS)
  intro φ hφ hc hs
  have hcts : ∀ {ψ : E → G}, ContinuousOn ψ S → Continuous fun x => φ x • ψ x := by
    intro ψ hψ
    refine continuous_of_tsupport fun x hx => ?_
    have hx' : x ∈ S := hs (closure_mono (Function.support_smul_subset_left φ _) hx)
    exact hφ.continuous.continuousAt.smul (hψ.continuousAt (hS.mem_nhds hx'))
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun x => fderiv ℝ φ x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)
  have i1 : Integrable (fun x => φ x • fderiv ℝ u x v) μ :=
    (hcts hdu).integrable_of_hasCompactSupport hc.smul_right
  have i2 : Integrable (fun x => φ x • u x) μ :=
    (hcts hu.continuousOn).integrable_of_hasCompactSupport hc.smul_right
  have i3 : Integrable (fun x => fderiv ℝ φ x v • u x) μ := by
    have hcont : Continuous fun x => fderiv ℝ φ x v • u x := by
      refine continuous_of_tsupport fun x hx => ?_
      have hx1 : x ∈ tsupport fun x => fderiv ℝ φ x v :=
        closure_mono (Function.support_smul_subset_left _ _) hx
      have hx2 : x ∈ S := hs (tsupport_fderiv_apply_subset ℝ v hx1)
      exact hdφ.continuousAt.smul (hu.continuousOn.continuousAt (hS.mem_nhds hx2))
    exact hcont.integrable_of_hasCompactSupport hdφc.smul_right
  have i4 : Integrable (fun x => φ x • h x) μ := by
    have hK : IntegrableOn h (tsupport φ) μ := hh.integrableOn_compact_subset hs hc
    have : IntegrableOn (fun x => φ x • h x) (tsupport φ) μ :=
      hK.continuousOn_smul hφ.continuous.continuousOn hc
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    exact (Function.support_smul_subset_left φ h).trans (subset_tsupport φ)
  have ibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (f := φ) (g := u) (v := v)
    i3 i1 i2 (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => (hu.contDiffAt (hS.mem_nhds (hs hx))).differentiableAt (by simp))
  simp only [smul_sub]
  rw [integral_sub i1 i4, ibp, hw φ hφ hc hs, neg_neg, sub_self]

end

namespace WeakDerivative

open MeasureTheory
open scoped ContDiff

/-- **A weak directional derivative of a `C¹` map is the classical one.** Let `u` be `C¹` on an open
subset `S` of a finite-dimensional real normed space `E`, let `v ∈ E`, and let `h` be locally integrable
on `S` with `∫ (∂_v φ) u = - ∫ φ h` for all real test functions `φ` with compact support in `S`. Then
`Du(x) v = h x` for almost every `x ∈ S`. -/
theorem ae_fderiv_eq_of_integral_smul_eq_neg {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {S : Set E} (hS : IsOpen S)
    {u h : E → G} (hu : ContDiffOn ℝ 1 u S) (v : E) (hh : LocallyIntegrableOn h S μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ x, fderiv ℝ φ x v • u x ∂μ = -∫ x, φ x • h x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ S → fderiv ℝ u x v = h x := by
  first
  | exact _root_.solution hS hu v hh hw
  | (apply _root_.solution <;> assumption)

end WeakDerivative
