import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Dependence on a parameter in `C^∞_loc`. Let `Λ`, `X`, `Y` be real normed spaces, `O ⊆ X` open, and
`G : Λ → X → Y` such that `(p, x) ↦ G p x` is `C^∞` on `Λ × O`. If `p k → p₀`, then `G (p k) → G p₀` in
`C^∞_loc(O)`: every derivative converges uniformly on every compact subset of `O`. -/
theorem tendstoCInftyLocOn_of_contDiffOn_prod {Λ X Y : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : Λ → X → Y) (O : Set X) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun q : Λ × X => G q.1 q.2) (univ ×ˢ O)) (p : ℕ → Λ) (p₀ : Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    TendstoCInftyLocOn (fun k => G (p k)) (G p₀) O := by
  sorry

end JHolomorphic
