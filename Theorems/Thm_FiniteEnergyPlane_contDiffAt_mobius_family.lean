import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- The three-parameter family of disk automorphisms `(p, z) ↦ e^{i p₂} (z - a) / (1 - ā z)` with `a = p₀ + i p₁` is jointly `Cⁿ` near every point `(p, z)` with `‖p‖ ≤ 1/2` (sup norm) and `‖z‖ ≤ 1`. -/
theorem contDiffAt_mobius_family (n : WithTop ℕ∞) (x : (Fin 3 → ℝ) × ℂ)
    (hx1 : ‖x.1‖ ≤ 1 / 2) (hx2 : ‖x.2‖ ≤ 1) :
    ContDiffAt ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      Complex.exp ((x.1 2 : ℂ) * Complex.I) *
        ((x.2 - ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) * x.2))) x := by
  sorry

end FiniteEnergyPlane
