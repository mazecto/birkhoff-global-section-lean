import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Mixed second differences on a product.** Let `S ⊆ P` and `B ⊆ E` be open convex subsets of
real normed spaces and `Φ` a `C²` map on `S × B` with `‖D² Φ‖ ≤ M`. Then for `p, p' ∈ S` and
`b, b' ∈ B`, `‖Φ(p', b') - Φ(p', b) - Φ(p, b') + Φ(p, b)‖ ≤ M ‖p' - p‖ ‖b' - b‖`. -/
theorem norm_sub_sub_add_le_of_iteratedFDeriv_two_le {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set P} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {Φ : P × E → F} (hΦ : ContDiffOn ℝ 2 Φ (S ×ˢ B)) {M : ℝ}
    (hM : ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ 2 Φ w‖ ≤ M) {p p' : P} (hp : p ∈ S) (hp' : p' ∈ S)
    {b b' : E} (hb : b ∈ B) (hb' : b' ∈ B) :
    ‖Φ (p', b') - Φ (p', b) - Φ (p, b') + Φ (p, b)‖ ≤ M * ‖p' - p‖ * ‖b' - b‖ := by
  sorry

end Nemytskii
