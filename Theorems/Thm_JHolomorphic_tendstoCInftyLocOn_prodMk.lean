import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Pairs of `C^∞_loc`-convergent sequences. Let `f k → f₀` and `g k → g₀` in `C^∞_loc(O)` be smooth maps on the open set
`O ⊆ X` with values in `Y` and `Z`. Then `x ↦ (f k x, g k x)` converges to `x ↦ (f₀ x, g₀ x)` in `C^∞_loc(O)`. -/
theorem tendstoCInftyLocOn_prodMk {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set X}
    (hO : IsOpen O) (f : ℕ → X → Y) (f₀ : X → Y) (g : ℕ → X → Z) (g₀ : X → Z)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O) (hf₀ : ContDiffOn ℝ ∞ f₀ O)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) O) (hg₀ : ContDiffOn ℝ ∞ g₀ O)
    (hff : TendstoCInftyLocOn f f₀ O) (hgg : TendstoCInftyLocOn g g₀ O) :
    TendstoCInftyLocOn (fun k x => (f k x, g k x)) (fun x => (f₀ x, g₀ x)) O := by
  sorry

end JHolomorphic
