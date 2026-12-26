import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem slfa_main (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hper : ∀ s, w (s + 1) = w s)
    (h0 : ∀ s, w s ≠ 0) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ s, θ (s + 1) = θ s + 2 * π * k) ∧
      (∀ s, w s = (‖w s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) ∧ HasLoopWind w k := by
  have hdw : ContDiff ℝ ∞ (deriv w) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 hw).2
  set g : ℝ → ℂ := fun s => deriv w s / w s with hg
  have hgc : ContDiff ℝ ∞ g := by
    simp only [hg, div_eq_mul_inv]
    exact hdw.mul (hw.inv h0)
  set L : ℝ → ℂ := fun s => Complex.log (w 0) + ∫ x in (0 : ℝ)..s, g x with hL
  have hLd : ∀ s, HasDerivAt L (g s) s := fun s =>
    (intervalIntegral.integral_hasDerivAt_right (hgc.continuous.intervalIntegrable _ _)
      (hgc.continuous.stronglyMeasurableAtFilter _ _) hgc.continuous.continuousAt).const_add _
  have hLs : ContDiff ℝ ∞ L := by
    rw [contDiff_infty_iff_deriv (𝕜 := ℝ)]
    exact ⟨fun s => (hLd s).differentiableAt, by rwa [funext fun s => (hLd s).deriv]⟩
  have hwd : ∀ s, HasDerivAt w (deriv w s) s := fun s =>
    (hw.differentiable (by simp) s).hasDerivAt
  have hexp : ∀ s, w s = Complex.exp (L s) := by
    have hd : ∀ s, HasDerivAt (fun s => w s * Complex.exp (-L s)) 0 s := by
      intro s
      refine ((hwd s).mul (hLd s).neg.cexp).congr_deriv ?_
      simp only [hg]
      field_simp [h0 s]
      ring
    intro s
    have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) s 0
    simp only [hL, intervalIntegral.integral_same, add_zero, Complex.exp_neg,
      Complex.exp_log (h0 0), mul_inv_cancel₀ (h0 0)] at h1
    simp only [hL]
    have h2 := Complex.exp_ne_zero (Complex.log (w 0) + ∫ x in (0 : ℝ)..s, g x)
    field_simp at h1
    exact h1
  have hconst : ∀ s, L (s + 1) - L s = L 1 - L 0 := by
    have hgp : ∀ s, g (s + 1) = g s := by
      intro s
      have : deriv w (s + 1) = deriv w s := by
        rw [← deriv_comp_add_const w 1 s]
        exact congrArg (fun f => deriv f s) (funext hper)
      simp only [hg, this, hper]
    have hd : ∀ s, HasDerivAt (fun s => L (s + 1) - L s) 0 s := by
      intro s
      have := ((hLd (s + 1)).comp_add_const s 1).sub (hLd s)
      rwa [hgp, sub_self] at this
    intro s
    have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) s 0
    simpa using h1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, L 1 = L 0 + k * (2 * π * Complex.I) := by
    rw [← Complex.exp_eq_exp_iff_exists_int, ← hexp, ← hexp]
    simpa using hper 0
  have hθs : ContDiff ℝ ∞ (fun s => (L s).im) := Complex.imCLM.contDiff.comp hLs
  have hθp : ∀ s, (L (s + 1)).im = (L s).im + 2 * π * k := by
    intro s
    have h1 := hconst s
    rw [hk] at h1
    have h2 : L (s + 1) = L s + k * (2 * π * Complex.I) := by linear_combination h1
    rw [h2]; simp; ring
  have hpol : ∀ s, w s = (‖w s‖ : ℂ) * Complex.exp (((L s).im : ℂ) * Complex.I) := by
    intro s
    conv_rhs => rw [hexp s, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]
    exact hexp s
  refine ⟨fun s => (L s).im, k, hθs, hθp, hpol, hw.continuous, hper, h0, _, hθs.continuous,
    hpol, ?_⟩
  have := hθp 0
  rw [zero_add] at this
  simp only [this]; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hper : ∀ s, w (s + 1) = w s) (h0 : ∀ s, w s ≠ 0) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ s, θ (s + 1) = θ s + 2 * π * k) ∧
      (∀ s, w s = (‖w s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) ∧ HasLoopWind w k :=
  slfa_main w hw hper h0

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A smooth `1`-periodic loop `w` in `ℂ \ {0}` has a smooth angle: `w = |w| e^{iθ}` with `θ` smooth and
`θ(s + 1) = θ(s) + 2πk`, where the integer `k` is the winding number of `w`. -/
theorem exists_contDiff_polar_of_periodic (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hper : ∀ s, w (s + 1) = w s) (h0 : ∀ s, w s ≠ 0) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ s, θ (s + 1) = θ s + 2 * π * k) ∧
      (∀ s, w s = (‖w s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) ∧ HasLoopWind w k := by
  first
  | exact _root_.solution w hw hper h0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
