import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Convergence of first jets. Let `fs k, f : X → Y` be smooth on the open set `O` with `fs k → f` in
`C^∞_loc(O)`. Then `x ↦ (x, D(fs k)(x))` converges to `x ↦ (x, Df(x))` in `C^∞_loc(O)`. -/
theorem tendstoCInftyLocOn_prodMk_fderiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O) (fs : ℕ → X → Y)
    (f : X → Y) (hfs : ∀ k, ContDiffOn ℝ ∞ (fs k) O) (hf : ContDiffOn ℝ ∞ f O)
    (hconv : TendstoCInftyLocOn fs f O) :
    TendstoCInftyLocOn (fun k x => (x, fderiv ℝ (fs k) x)) (fun x => (x, fderiv ℝ f x)) O := by
  sorry

end JHolomorphic
