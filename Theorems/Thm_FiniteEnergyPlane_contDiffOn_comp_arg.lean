import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open scoped Real ContDiff

/-- A `1`-periodic `C^n` map `f : ℝ → F`, read through the angle, `z ↦ f (arg z / 2π)`, is `C^n`
on `ℂ \ {0}`. -/
theorem contDiffOn_comp_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ n f) (hper : Function.Periodic f 1) :
    ContDiffOn ℝ n (fun z : ℂ => f (Complex.arg z / (2 * π))) {0}ᶜ := by
  sorry

end FiniteEnergyPlane
