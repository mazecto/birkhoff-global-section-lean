import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Derivative in the parameter, at the identity `p = 0`, of the family `p ↦ e^{i p₂} (z - a) / (1 - ā z)`, `a = p₀ + i p₁`, evaluated at a point `z` of the closed unit disk: it is `-h₀ (1 - z²) - h₁ i (1 + z²) + h₂ i z`. -/
theorem fderiv_mobius_family_zero (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun p : Fin 3 → ℝ =>
      Complex.exp ((p 2 : ℂ) * Complex.I) *
        ((z - ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * z))) 0 h =
      -(h 0 : ℂ) * (1 - z ^ 2) - (h 1 : ℂ) * (Complex.I * (1 + z ^ 2)) +
        (h 2 : ℂ) * (Complex.I * z) := by
  sorry

end FiniteEnergyPlane
