import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem exists_bound_iteratedFDerivWithin_comp_aux {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (m : ℕ) (M₁ M₂ : ℝ) :
    ∃ M : ℝ, ∀ (g : Y → Z) (f : X → Y) (s : Set X) (t : Set Y), UniqueDiffOn ℝ s →
      UniqueDiffOn ℝ t → ContDiffOn ℝ m g t → ContDiffOn ℝ m f s → Set.MapsTo f s t → ∀ x ∈ s,
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ M₁) →
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ M₂) →
      ‖iteratedFDerivWithin ℝ m (fun y => g (f y)) s x‖ ≤ M := by
  refine ⟨(m.factorial : ℝ) * M₁ * (max 1 M₂) ^ m, ?_⟩
  intro g f s t hs ht hg hf hst x hx h1 h2
  exact norm_iteratedFDerivWithin_comp_le hg hf le_rfl ht hs hst hx h1 fun i hi him =>
    (h2 i him).trans ((le_max_right _ _).trans
      (le_self_pow₀ (le_max_left _ _) (Nat.one_le_iff_ne_zero.1 hi)))

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (m : ℕ) (M₁ M₂ : ℝ) :
    ∃ M : ℝ, ∀ (g : Y → Z) (f : X → Y) (s : Set X) (t : Set Y), UniqueDiffOn ℝ s →
      UniqueDiffOn ℝ t → ContDiffOn ℝ m g t → ContDiffOn ℝ m f s → Set.MapsTo f s t → ∀ x ∈ s,
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ M₁) →
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ M₂) →
      ‖iteratedFDerivWithin ℝ m (fun y => g (f y)) s x‖ ≤ M :=
  exists_bound_iteratedFDerivWithin_comp_aux m M₁ M₂

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Uniform bound for the `m`-th derivative of a composition. For every `m`, `M₁`, `M₂` there is a constant `M`
such that, whenever `g` is `Cᵐ` on `t`, `f` is `Cᵐ` on `s` with `f(s) ⊆ t` (`s`, `t` of unique differentiability), and
at a point `x ∈ s` the derivatives of order `≤ m` of `g` at `f x` are bounded by `M₁` and those of `f` at `x` by `M₂`,
the `m`-th derivative of `g ∘ f` at `x` is bounded by `M`. -/
theorem exists_bound_iteratedFDerivWithin_comp {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (m : ℕ) (M₁ M₂ : ℝ) :
    ∃ M : ℝ, ∀ (g : Y → Z) (f : X → Y) (s : Set X) (t : Set Y), UniqueDiffOn ℝ s →
      UniqueDiffOn ℝ t → ContDiffOn ℝ m g t → ContDiffOn ℝ m f s → Set.MapsTo f s t → ∀ x ∈ s,
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ M₁) →
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ M₂) →
      ‖iteratedFDerivWithin ℝ m (fun y => g (f y)) s x‖ ≤ M := by
  first
  | exact _root_.solution m M₁ M₂
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
