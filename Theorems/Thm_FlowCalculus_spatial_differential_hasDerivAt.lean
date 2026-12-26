import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped ContDiff

theorem FlowCalculus.spatial_differential_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (X : ℝ → E → E) (hX : ContDiff ℝ ∞ (fun p : ℝ × E => X p.1 p.2))
    (ψ : ℝ → E → E) (hψ : ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2))
    (hflow : ∀ t y, HasDerivAt (fun s => ψ s y) (X t (ψ t y)) t)
    (t : ℝ) (y v : E) :
    HasDerivAt (fun s => fderiv ℝ (ψ s) y v)
      (fderiv ℝ (X t) (ψ t y) (fderiv ℝ (ψ t) y v)) t := by sorry
