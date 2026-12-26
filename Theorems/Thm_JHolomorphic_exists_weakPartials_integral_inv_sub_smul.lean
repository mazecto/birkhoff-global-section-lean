import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Let `E` be a finite-dimensional complex normed space, `2 < p < ∞`, `R > 0`, and let
`g ∈ L^p(ℂ; E)` vanish outside the disc `B_R(0)`. Then `w(z) = ∫ (z - ζ)⁻¹ g(ζ) dζ` is continuous on
`B_R(0)` and has weak partial derivatives `wₛ`, `wₜ ∈ L^p(B_R(0))` on `B_R(0)` with
`wₛ + i wₜ = 2π g` almost everywhere on `B_R(0)`. -/
theorem exists_weakPartials_integral_inv_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (p R : ℝ) (hp : 2 < p) (hR : 0 < R)
    (g : ℂ → E) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hsupp : Function.support g ⊆ ball 0 R) :
    ContinuousOn (fun z => ∫ ζ, (z - ζ)⁻¹ • g ζ) (ball 0 R) ∧
      ∃ ws wt : ℂ → E, HasWeakPartialsOn (ball 0 R) (fun z => ∫ ζ, (z - ζ)⁻¹ • g ζ) ws wt ∧
        MemLp ws (ENNReal.ofReal p) (volume.restrict (ball 0 R)) ∧
        MemLp wt (ENNReal.ofReal p) (volume.restrict (ball 0 R)) ∧
        ∀ᵐ z ∂(volume.restrict (ball 0 R)), ws z + Complex.I • wt z = (2 * Real.pi : ℂ) • g z := by
  sorry

end JHolomorphic
