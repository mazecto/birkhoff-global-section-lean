import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Baire selection of a continuous partner map. Let `f : ℂ → X` be continuous on open sets `W`
and `V`, locally injective on `V`, and suppose every point of `W` outside a countable set `E`
has a different point of `V` with the same image under `f`. Then on some ball in `W` there is a
continuous map `g` into `V` with `f ∘ g = f` and `g z₁ ≠ z₁` at the centre. -/
theorem exists_continuousOn_partner_of_forall_exists {X : Type*} [TopologicalSpace X]
    [T2Space X] (f : ℂ → X) (W V : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hV : IsOpen V)
    (hfW : ContinuousOn f W) (hfV : ContinuousOn f V)
    (hloc : ∀ ζ ∈ V, ∃ δ > (0 : ℝ), Set.InjOn f (ball ζ δ))
    (E : Set ℂ) (hE : E.Countable) (hpart : ∀ z ∈ W \ E, ∃ z' ∈ V, z' ≠ z ∧ f z' = f z) :
    ∃ z₁ : ℂ, ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ, ball z₁ r ⊆ W ∧ ContinuousOn g (ball z₁ r) ∧
      Set.MapsTo g (ball z₁ r) V ∧ g z₁ ≠ z₁ ∧ ∀ z ∈ ball z₁ r, f (g z) = f z := by
  sorry

end FiniteEnergyPlane
