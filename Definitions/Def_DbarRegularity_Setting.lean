import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Basic

/-!
# Basic objects for the `L^p` theory of the Cauchy–Riemann operator

* `maximalFunction f` is the Hardy–Littlewood maximal function of `f : ℝ^d → ℂ`
  (E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  1970, Chapter I, § 1.1, formula (2)), with values in `[0, ∞]`.
* `closedCube a s` is the closed cube `∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d`.
* `dbar φ` is the Cauchy–Riemann operator `∂φ/∂s + i ∂φ/∂t` on maps `φ : ℂ → E`, `z = s + i t`,
  without the factor `1/2` (C. Abbas, H. Hofer, *Holomorphic Curves and Global Questions in
  Contact Geometry*, Birkhäuser 2019, § 4.2).
* `sobolevNorm k p U φ` is the `W^{k,p}(U)` norm `∑_{j ≤ k} ‖D^j φ‖_{L^p(U)}` of a map
  `φ : ℂ → E`, where `D^j φ` is the `j`-th Fréchet derivative and `‖·‖` its operator norm.
-/

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

/-- The Hardy–Littlewood maximal function
`M f (x) = sup_{r > 0} (1 / |B(x, r)|) ∫_{B(x, r)} |f(y)| dy`, valued in `[0, ∞]`. -/
def maximalFunction {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ

/-- The closed cube `{x | ∀ i, aᵢ ≤ xᵢ ≤ aᵢ + s}` in `ℝ^d` with corner `a` and side length `s`. -/
def closedCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + s}

/-- The Cauchy–Riemann operator `∂̄φ = ∂φ/∂s + i ∂φ/∂t` for `φ : ℂ → E` and `z = s + i t`. -/
def dbar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ φ z 1 + Complex.I • fderiv ℝ φ z Complex.I

/-- The `W^{k,p}(U)` norm `∑_{j = 0}^{k} ‖D^j φ‖_{L^p(U)}` of `φ : ℂ → E`, where `D^j φ` is the
`j`-th Fréchet derivative over `ℝ`, measured in the operator norm. -/
def sobolevNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : ℝ≥0∞)
    (U : Set ℂ) (φ : ℂ → E) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ j φ) p (volume.restrict U)

end

end DbarRegularity
