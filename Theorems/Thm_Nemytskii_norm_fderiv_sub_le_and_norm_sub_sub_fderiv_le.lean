import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib

section

set_option autoImplicit false
open Metric Set Filter Topology
open scoped ContDiff

private theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : IsOpen s)
    (hc : Convex ℝ s) {f : E → F} (hf : ContDiffOn ℝ 2 f s) {M : ℝ}
    (hM : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ ∧
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by

  have hDf : ContDiffOn ℝ 1 (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hs (by norm_num)
  have hf' (z : E) (hz : z ∈ s) : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by norm_num) z hz).differentiableAt (hs.mem_nhds hz)
  have hDf' (z : E) (hz : z ∈ s) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hDf.differentiableOn one_ne_zero z hz).differentiableAt (hs.mem_nhds hz)
  have hDD (z : E) (hz : z ∈ s) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM z hz
  have hLip (z : E) (hz : z ∈ s) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖z - x‖ :=
    hc.norm_image_sub_le_of_norm_fderiv_le hDf' hDD hx hz
  refine ⟨hLip y hy, ?_⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hseg := hc.segment_subset hx hy
  rw [sq, ← mul_assoc]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf' z (hseg hz))
    (fun z hz => (hLip z (hseg hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM₀))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

end

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Lipschitz derivative and quadratic Taylor bound.** Let `f` be `C²` on an open convex set `s`
of a real normed space, with `‖D² f‖ ≤ M` on `s`. Then for `x, y ∈ s`,
`‖Df(y) - Df(x)‖ ≤ M ‖y - x‖` and `‖f y - f x - Df(x)(y - x)‖ ≤ M ‖y - x‖²`. -/
theorem norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : IsOpen s)
    (hc : Convex ℝ s) {f : E → F} (hf : ContDiffOn ℝ 2 f s) {M : ℝ}
    (hM : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ ∧
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  first
  | exact _root_.solution hs hc hf hM hx hy
  | (apply _root_.solution <;> assumption)

end Nemytskii
