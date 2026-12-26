import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open Filter Topology
open scoped ContDiff

/-- Let `Φ : F × E → G` be `C²` at `(z, y)` and suppose the partial derivative of `Φ` in the second
variable at `y`, `w ↦ D_v Φ (w, y)`, is constant (equal to `L`) for `w` near `z`. Then the mixed
second derivative `D²Φ (z, y) ((0, h), (a, 0))` vanishes for all `a : F` and `h : E`. -/
theorem fderiv_fderiv_inr_inl_eq_zero {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F × E → G) (z : F) (y : E) (L : E →L[ℝ] G) (hΦ : ContDiffAt ℝ 2 Φ (z, y))
    (hL : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun v => Φ (w, v)) y = L) (a : F) (h : E) :
    fderiv ℝ (fderiv ℝ Φ) (z, y) (0, h) (a, 0) = 0 := by
  sorry

end JHolomorphic
