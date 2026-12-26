import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer's energy and the `dλ`-energy are invariant under holomorphic changes of variables. Let
`W ⊆ ℂ` be measurable and let `f : ℂ → ℂ` be complex differentiable at every point of `W` and
injective on `W`. If `aCoord H ∘ u` and `proj H ∘ u` are differentiable at every point of `f '' W`,
then the energy and the `dλ`-energy of `u ∘ f` on `W` equal those of `u` on `f '' W`. -/
theorem energy_comp_of_injOn {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (f : ℂ → ℂ) (W : Set ℂ)
    (hW : MeasurableSet W) (hf : ∀ z ∈ W, DifferentiableAt ℂ f z) (hinj : Set.InjOn f W)
    (ha : ∀ z ∈ W, DifferentiableAt ℝ (fun y => aCoord H (u y)) (f z))
    (hp : ∀ z ∈ W, DifferentiableAt ℝ (fun y => proj H (u y)) (f z)) :
    energy H W (fun z => u (f z)) = energy H (f '' W) u ∧
      dlambdaEnergy H W (fun z => u (f z)) = dlambdaEnergy H (f '' W) u := by
  sorry

end FiniteEnergyPlane
