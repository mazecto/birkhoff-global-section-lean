import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem pae_fderiv_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (f : ℂ → ℂ) (z c : ℂ) (hf : HasDerivAt f c z)
    (hg : DifferentiableAt ℝ g (f z)) (v : ℂ) :
    fderiv ℝ (fun w => g (f w)) z v = fderiv ℝ g (f z) (c * v) := by
  have hfR : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) z :=
    HasFDerivAt.restrictScalars ℝ hf.hasFDerivAt
  have := (hg.hasFDerivAt.comp z hfR).fderiv
  rw [show (fun w => g (f w)) = g ∘ f from rfl, this]
  simp [mul_comm]

private theorem pae_complex_decomp (c : ℂ) : c = (c.re : ℝ) • (1 : ℂ) + (c.im : ℝ) • Complex.I := by
  apply Complex.ext <;> simp

private theorem pae_complex_decomp_I (c : ℂ) :
    c * Complex.I = (-c.im : ℝ) • (1 : ℂ) + (c.re : ℝ) • Complex.I := by
  apply Complex.ext <;> simp

private theorem ds_dt_comp_of_hasDerivAt_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (f : ℂ → ℂ) (z c : ℂ) (hf : HasDerivAt f c z)
    (hg : DifferentiableAt ℝ g (f z)) :
    ds (fun w => g (f w)) z = c.re • ds g (f z) + c.im • dt g (f z) ∧
      dt (fun w => g (f w)) z = -c.im • ds g (f z) + c.re • dt g (f z) := by
  constructor
  · simp only [ds, dt]
    rw [pae_fderiv_comp_apply g f z c hf hg, mul_one]
    conv_lhs => rw [pae_complex_decomp c]
    rw [map_add, map_smul, map_smul]
  · simp only [ds, dt]
    rw [pae_fderiv_comp_apply g f z c hf hg, pae_complex_decomp_I, map_add, map_smul, map_smul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (f : ℂ → ℂ) (z c : ℂ) (hf : HasDerivAt f c z)
    (hg : DifferentiableAt ℝ g (f z)) :
    ds (fun w => g (f w)) z = c.re • ds g (f z) + c.im • dt g (f z) ∧
      dt (fun w => g (f w)) z = -c.im • ds g (f z) + c.re • dt g (f z) :=
  ds_dt_comp_of_hasDerivAt_aux g f z c hf hg

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Partial derivatives `∂ₛ`, `∂ₜ` of `g ∘ f` for a complex-differentiable change of variables
`f` with `f'(z) = c`: `∂ₛ(g ∘ f)(z) = (Re c) ∂ₛg(f z) + (Im c) ∂ₜg(f z)` and
`∂ₜ(g ∘ f)(z) = -(Im c) ∂ₛg(f z) + (Re c) ∂ₜg(f z)`. -/
theorem ds_dt_comp_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (f : ℂ → ℂ) (z c : ℂ) (hf : HasDerivAt f c z)
    (hg : DifferentiableAt ℝ g (f z)) :
    ds (fun w => g (f w)) z = c.re • ds g (f z) + c.im • dt g (f z) ∧
      dt (fun w => g (f w)) z = -c.im • ds g (f z) + c.re • dt g (f z) := by
  first
  | exact _root_.solution g f z c hf hg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
