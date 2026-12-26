import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Near a point where its derivative is injective, a `C¹` map `ℂ → E` is not contained in the
range of a `C¹` curve: every neighbourhood contains a point mapped outside that range. -/
theorem exists_notMem_range_of_injective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℂ → E) (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ)
    (z : ℂ) (hf : ContDiffAt ℝ 1 f z) (hinj : Function.Injective (fderiv ℝ f z))
    (O : Set ℂ) (hO : O ∈ 𝓝 z) : ∃ y ∈ O, f y ∉ Set.range γ := by
  sorry

end FiniteEnergyPlane
