import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Injective limits of embedded pseudoholomorphic disks are immersed (dimension four). -/
theorem injective_fderiv_of_tendstoCInftyLocOn_of_injOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (ball z₀ r) ∧ Set.MapsTo (u k) (ball z₀ r) O ∧
      IsJHolomorphicOn J (ball z₀ r) (u k))
    (huinj : ∀ k, Set.InjOn (u k) (ball z₀ r))
    (huimm : ∀ k, ∀ z ∈ ball z₀ r, Function.Injective (fderiv ℝ (u k) z))
    (hv : ContDiffOn ℝ ∞ v (ball z₀ r) ∧ Set.MapsTo v (ball z₀ r) O ∧
      IsJHolomorphicOn J (ball z₀ r) v)
    (hconv : TendstoCInftyLocOn u v (ball z₀ r)) (hvinj : Set.InjOn v (ball z₀ r)) :
    Function.Injective (fderiv ℝ v z₀) := by
  sorry

end JHolomorphic
