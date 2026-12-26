import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Locally bounded derivatives and pointwise convergence give `C^∞_loc` convergence. Let `U ⊆ X` be open, `X` and `Y`
finite-dimensional, and let `f k : X → Y` be smooth on `U` with `f k → g` pointwise on `U`. Suppose that for every `x ∈ U` and
every `m` the derivatives `Dᵐ (f k)` are bounded near `x`, uniformly for all large `k`. Then `f k → g` in `C^∞_loc(U)`. -/
theorem tendstoCInftyLocOn_of_locally_bounded {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y) (g : X → Y) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U)
    (hb : ∀ x ∈ U, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, ‖iteratedFDeriv ℝ m (f p.1) p.2‖ ≤ M)
    (hlim : ∀ x ∈ U, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    TendstoCInftyLocOn f g U := by
  sorry

end JHolomorphic
