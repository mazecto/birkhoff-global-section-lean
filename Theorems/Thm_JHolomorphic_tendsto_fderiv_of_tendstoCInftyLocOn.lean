import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Values and first derivatives of a `C^∞_loc`-convergent sequence at converging points. Let `f k → g` in `C^∞_loc(O)`, `O` open
in a finite-dimensional space, with `g` smooth on `O`. If `κ i → ∞` and `x i → x₀ ∈ O` along a filter, then
`f (κ i) (x i) → g x₀` and `D(f (κ i))(x i) → Dg(x₀)`. -/
theorem tendsto_fderiv_of_tendstoCInftyLocOn {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O)
    (f : ℕ → X → Y) (g : X → Y) (hg : ContDiffOn ℝ ∞ g O) (hfg : TendstoCInftyLocOn f g O)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (x : ι → X) (x₀ : X) (hx₀ : x₀ ∈ O) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => f (κ i) (x i)) l (𝓝 (g x₀)) ∧
      Tendsto (fun i => fderiv ℝ (f (κ i)) (x i)) l (𝓝 (fderiv ℝ g x₀)) := by
  sorry

end JHolomorphic
