import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_triangular_form_of_source

section




namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- no integral curve tends to a source in forward time -/
private theorem ssd_not_tendsto (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (σ : ℝ → ℂ) (a : ℝ)
    (hσ : ∀ t ≥ a, HasDerivAt σ (X (σ t)) t) (hne : ∀ t ≥ a, σ t ≠ z₀) :
    ¬ Tendsto σ atTop (𝓝 z₀) := by
  intro h
  obtain ⟨M, -, -, -, -, -, -, hM⟩ := exists_triangular_form_of_source X z₀ hX hX0 htr hdet univ univ_mem
  set g : ℝ → ℝ := fun t => Complex.normSq (M (σ t - z₀)) with hg
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hNc : Continuous fun w => Complex.normSq (M (w - z₀)) := Complex.continuous_normSq.comp
      (M.continuous.comp (continuous_id.sub continuous_const))
    exact (hNc.tendsto' z₀ 0 (by simp)).comp h
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  set c := max a b with hc
  have hd : ∀ t ≥ c, HasDerivAt g (2 * (starRingEnd ℂ (M (σ t - z₀)) * M (X (σ t))).re) t := by
    intro t ht
    have h : HasDerivAt (fun t => M (σ t - z₀)) (M (X (σ t))) t :=
      M.hasFDerivAt.comp_hasDerivAt t ((hσ t ((le_max_left _ _).trans ht)).sub_const z₀)
    have h1 : HasDerivAt (fun t => (M (σ t - z₀)).re) (M (X (σ t))).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have h2 : HasDerivAt (fun t => (M (σ t - z₀)).im) (M (X (σ t))).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
    refine (((h1.mul h1).add (h2.mul h2)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp [hg, Complex.normSq_apply]
  have hmono : MonotoneOn g (Ici c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici c)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' : c ≤ t := interior_subset ht
    rw [(hd t ht').deriv]
    exact (mul_pos two_pos ((hM (σ t) (hb t ((le_max_right _ _).trans ht')).le).2
      (hne t ((le_max_left _ _).trans ht')))).le
  have hpos : 0 < g c := Complex.normSq_pos.2 fun h => hne c (le_max_left _ _)
    (sub_eq_zero.1 (M.injective (by rw [h, map_zero])))
  have := ge_of_tendsto hlim ((eventually_ge_atTop c).mono fun t ht => hmono self_mem_Ici ht ht)
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (σ : ℝ → ℂ) (a : ℝ)
    (hσ : ∀ t ≥ a, HasDerivAt σ (X (σ t)) t) (hne : ∀ t ≥ a, σ t ≠ z₀) :
    ¬ Tendsto σ atTop (𝓝 z₀) :=
  ssd_not_tendsto X z₀ hX hX0 htr hdet σ a hσ hne

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `z₀` be a zero of a planar vector field `X` whose linearization there has positive trace and determinant. An integral
curve of `X` on `[a, ∞)` that avoids `z₀` does not tend to `z₀` at `+∞`. -/
theorem not_tendsto_atTop_of_source (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (σ : ℝ → ℂ) (a : ℝ)
    (hσ : ∀ t ≥ a, HasDerivAt σ (X (σ t)) t) (hne : ∀ t ≥ a, σ t ≠ z₀) :
    ¬ Tendsto σ atTop (𝓝 z₀) := by
  first
  | exact _root_.solution X z₀ hX hX0 htr hdet σ a hσ hne
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
