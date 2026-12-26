import Mathlib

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
      (iteratedFDeriv ℝ m (fderiv ℝ f)) l S := by sorry

end IteratedFDeriv
