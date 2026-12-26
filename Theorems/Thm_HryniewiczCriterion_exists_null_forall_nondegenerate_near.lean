import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Let `P` be a periodic orbit of `H` and `g i` finitely many functions such that for every degenerate direction
`v` at `P`, `Y(T) v = v + β X_H`, some `∫₀ᵀ d(g i)(x(t)) Y(t)v dt - β g i (x(0))` is not zero. For almost every
`ε` the periodic orbits of `H + ∑ εᵢ gᵢ` near `P`, with `ε` near `0`, are non-degenerate. -/
theorem exists_null_forall_nondegenerate_near {ι : Type*} [Fintype ι] (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (g : ι → R4 → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgs : ∀ i, HasCompactSupport (g i))
    (P : PeriodicOrbit H) (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (hsep : ∀ (v : R4) (β : ℝ), fderiv ℝ H (P.x 0) v = 0 →
      (∀ a : ℝ, v ≠ a • hamiltonianVectorField H (P.x 0)) →
      Y P.T v = v + β • hamiltonianVectorField H (P.x 0) →
      ∃ i, (∫ t in (0 : ℝ)..P.T, fderiv ℝ (g i) (P.x t) (Y t v)) - β * g i (P.x 0) ≠ 0) :
    ∃ N : Set (ι → ℝ), volume N = 0 ∧ ∃ W ∈ 𝓝 ((0 : ι → ℝ), P.x 0, P.T), ∀ ε ∉ N,
      IsStrictlyStarShapedLevel (fun y => H y + ∑ i, ε i * g i y) →
      ∀ R : PeriodicOrbit (fun y => H y + ∑ i, ε i * g i y), (ε, R.x 0, R.T) ∈ W →
      ∀ Y' : ℝ → (R4 →L[ℝ] R4), IsLinearizedFlow (fun y => H y + ∑ i, ε i * g i y) R.x Y' →
      ∀ v : Fin 2 → ℝ,
        (linearizedXiPath (fun y => H y + ∑ i, ε i * g i y) R Y' 1).mulVec v = v → v = 0 := by sorry

end HryniewiczCriterion
