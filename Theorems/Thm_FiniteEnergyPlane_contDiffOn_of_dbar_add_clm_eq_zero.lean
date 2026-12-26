import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.Thm_JHolomorphic_contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_of_contDiffOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Basic

section




/-! # Interior regularity for linear Cauchy–Riemann equations -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

private lemma ker_memLp_of_continuousOn {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (p : ℝ≥0∞) : MemLp g p (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound (hg.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hC))

private theorem contDiffOn_of_dbar_add_clm_eq_zero_aux (U : Set ℂ) (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A U) (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (heq : ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0) :
    ContDiffOn ℝ ∞ f U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hts : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hεU
  have hm1 : ContDiff ℝ ∞ (fun z => (χ z : ℝ) • A z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact (χ.contDiff.contDiffAt).smul (hA.contDiffAt (hU.mem_nhds (hts hz)))
    · have : (fun z => (χ z : ℝ) • A z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
        have h0 : (χ y : ℝ) = 0 := image_eq_zero_of_notMem_tsupport hy
        show (χ y : ℝ) • A y = 0
        rw [h0]
        exact zero_smul ℝ (A y)
      exact contDiffAt_const.congr_of_eventuallyEq this
  set V := ball z₀ (ε / 4) with hV
  have hVU : V ⊆ U := (ball_subset_ball (by linarith)).trans hεU
  have hfV : ContDiffOn ℝ 1 f V := hf.mono hVU
  have hd : ContinuousOn (fderiv ℝ f) V := hfV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hd' : ∀ h : ℂ, ContinuousOn (fun z => fderiv ℝ f z h) V := fun h =>
    hd.clm_apply continuousOn_const
  let J : ℂ →L[ℝ] ℂ := (Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ
  have hJ : ∀ y, J y = Complex.I * y := fun y => rfl
  have key := JHolomorphic.contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero J
    (fun y => by rw [hJ, hJ, ← mul_assoc, Complex.I_mul_I]; ring)
    (fun z y => ((χ z : ℝ) • A z) y)
    ((hm1.comp contDiff_fst).clm_apply contDiff_snd) 4 (by norm_num) V isOpen_ball f
    (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) hfV.continuousOn
    (JHolomorphic.HasWeakPartialsOn.of_contDiffOn isOpen_ball hfV)
    (fun K hKV hK => ⟨ker_memLp_of_continuousOn hK ((hd' 1).mono hKV) _,
      ker_memLp_of_continuousOn hK ((hd' Complex.I).mono hKV) _⟩)
    ((ae_restrict_iff' isOpen_ball.measurableSet).2 (Eventually.of_forall fun z hz => by
      have h1 : (χ z : ℝ) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
      simp only [h1, one_smul, hJ]
      exact heq z (hVU hz)))
  exact (key.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).contDiffWithinAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (U : Set ℂ) (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A U) (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (heq : ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0) :
    ContDiffOn ℝ ∞ f U :=
  contDiffOn_of_dbar_add_clm_eq_zero_aux U hU A hA f hf heq

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Interior regularity for linear Cauchy–Riemann equations with smooth coefficients. Let `U ⊆ ℂ` be
open, `A` a smooth family of real-linear maps of `ℂ` on `U`, and `f` a `C¹` solution of
`∂ₛf + i ∂ₜf + A f = 0` on `U`. Then `f` is smooth on `U`. -/
theorem contDiffOn_of_dbar_add_clm_eq_zero (U : Set ℂ) (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A U) (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f U)
    (heq : ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0) :
    ContDiffOn ℝ ∞ f U := by
  first
  | exact _root_.solution U hU A hA f hf heq
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
