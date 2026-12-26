import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- A complex normal coordinate for the trivial cylinder `ℝ × x(ℝ)` adapted to a spanning disk. Let `e` be a
special spanning disk for the prime orbit `P = (x, T)` and `p ∈ x(ℝ)`. Then near `p` there is a smooth function
`N : V 1 → ℂ` on an open set `W ∋ p` (avoiding `0`) such that
* `N y = 0` exactly when `y ∈ ℝ × x(ℝ)`, i.e. `proj y ∈ x(ℝ)`;
* `N` is real on the points of `W` that lie on the closed disk `e(D)`;
* `N` is `J̃`-complex linear to first order along `ℝ × x(ℝ)`: `‖dN(y) v + i dN(y)(J̃(y) v)‖ ≤ M |N y| ‖v‖`
  for `y ∈ W`. -/
theorem exists_normalCoord_of_mem_range (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (p : V 1) (hp : p ∈ Set.range P.x) :
    ∃ (W : Set (V 1)) (N : V 1 → ℂ) (M : ℝ), IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ N W ∧
      (∀ y ∈ W, y ≠ 0 ∧ (N y = 0 ↔ proj H y ∈ Set.range P.x)) ∧
      (∀ y ∈ W, y ∈ e '' closedBall 0 1 → (N y).im = 0) ∧
      ∀ y ∈ W, ∀ v : V 1,
        ‖fderiv ℝ N y v + Complex.I * fderiv ℝ N y (Jtilde H J y v)‖ ≤ M * ‖N y‖ * ‖v‖ := by
  sorry

end FiniteEnergyPlane
