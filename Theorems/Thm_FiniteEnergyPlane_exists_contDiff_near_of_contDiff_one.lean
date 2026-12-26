import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Convolution

/-- Smoothing a compactly supported `C¹` function, with control of the support. -/
private theorem exists_contDiff_near_of_contDiff_one_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (U : Set E) (hU : IsOpen U) (hfU : tsupport f ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ x, |g x - f x| ≤ ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε := by
  borelize E
  have : ProperSpace E := FiniteDimensional.proper_real E
  let μ : Measure E := Measure.addHaar
  obtain ⟨r₀, hr₀, hr₀U⟩ := hfc.isCompact.exists_cthickening_subset_open hU hfU
  have hdc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have u1 := Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf.continuous) ε hε
  have u2 := Metric.uniformContinuous_iff.1
    ((hfc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hdc) ε hε
  obtain ⟨r₁, hr₁, h1⟩ := u1
  obtain ⟨r₂, hr₂, h2⟩ := u2
  set r := min r₀ (min r₁ r₂) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hφi : LocallyIntegrable (φ.normed μ) μ := φ.continuous_normed.locallyIntegrable
  have hL : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) := by
    ext a L v; simp [ContinuousLinearMap.precompR_apply]
  have hd : ∀ x, fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
    intro x
    have := (hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hφi hf x).fderiv
    rw [hL] at this
    exact this
  have hsupp : tsupport (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ⊆ cthickening r₀ (tsupport f) := by
    refine closure_minimal ?_ isClosed_cthickening
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
    rw [φ.support_normed_eq] at ha
    refine mem_cthickening_of_dist_le (a + b) b r₀ _ (subset_tsupport _ hb) ?_
    have : ‖a‖ < r := by simpa using ha
    rw [dist_eq_norm, add_sub_cancel_right]
    exact this.le.trans (min_le_left _ _)
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f, ?_, ?_, hsupp.trans hr₀U, fun x => ⟨?_, ?_⟩⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.continuous.locallyIntegrable
  · exact hfc.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy => ?_
    exact (h1 ((mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  · rw [hd, ← dist_eq_norm]
    refine φ.dist_normed_convolution_le hdc.aestronglyMeasurable fun y hy => ?_
    exact (h2 ((mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (U : Set E) (hU : IsOpen U) (hfU : tsupport f ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ x, |g x - f x| ≤ ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε :=
  exists_contDiff_near_of_contDiff_one_aux f hf hfc U hU hfU ε hε

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Smooth approximation in `C¹` with control of the support. Let `f` be a compactly supported `C¹` function on a finite-dimensional
real normed space, `U` an open set containing the support of `f`, and `ε > 0`. There is a smooth compactly supported `g` with support in
`U` such that `|g - f| ≤ ε` and `|Dg - Df| ≤ ε` everywhere. -/
theorem exists_contDiff_near_of_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (U : Set E) (hU : IsOpen U) (hfU : tsupport f ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ x, |g x - f x| ≤ ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε := by
  first
  | exact _root_.solution f hf hfc U hU hfU ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
