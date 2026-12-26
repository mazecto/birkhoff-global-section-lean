import Mathlib

section


open Filter Topology Set
open scoped ContDiff NNReal
open Filter Topology

namespace IteratedFDeriv

private theorem tendstoUniformlyOn_fderiv_aux {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : E → F} {fs : ι → E → F}
    {S : Set E} (m : ℕ)
    (h : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ (m + 1) (fs k)) (iteratedFDeriv ℝ (m + 1) f) l S) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (fderiv ℝ (fs k)))
      (iteratedFDeriv ℝ m (fderiv ℝ f)) l S := by
  have key : ∀ g : E → F, iteratedFDeriv ℝ m (fderiv ℝ g) =
      (continuousMultilinearCurryRightEquiv' ℝ m E F) ∘ iteratedFDeriv ℝ (m + 1) g := by
    intro g
    funext x
    rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right]
    simp
  have h2 := (continuousMultilinearCurryRightEquiv' ℝ m E F).isometry.uniformContinuous.comp_tendstoUniformlyOn h
  simp_rw [key]
  exact h2

end IteratedFDeriv

open IteratedFDeriv

private theorem solution {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : E → F} {fs : ι → E → F}
    {S : Set E} (m : ℕ)
    (h : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ (m + 1) (fs k)) (iteratedFDeriv ℝ (m + 1) f) l S) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (fderiv ℝ (fs k)))
      (iteratedFDeriv ℝ m (fderiv ℝ f)) l S :=
  tendstoUniformlyOn_fderiv_aux m h

end

open Filter Topology Set
open scoped ContDiff NNReal

namespace IteratedFDeriv

/-- If the derivatives of order `m + 1` of `fs k` converge uniformly on `S` to those of `f`, then the
derivatives of order `m` of `D(fs k)` converge uniformly on `S` to those of `Df`. -/
theorem tendstoUniformlyOn_fderiv {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : E → F} {fs : ι → E → F}
    {S : Set E} (m : ℕ)
    (h : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ (m + 1) (fs k)) (iteratedFDeriv ℝ (m + 1) f) l S) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (fderiv ℝ (fs k)))
      (iteratedFDeriv ℝ m (fderiv ℝ f)) l S := by
  first
  | exact _root_.solution m h
  | (apply _root_.solution <;> assumption)

end IteratedFDeriv
