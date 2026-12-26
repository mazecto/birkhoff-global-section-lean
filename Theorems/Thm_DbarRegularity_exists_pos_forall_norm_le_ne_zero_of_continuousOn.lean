import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Basic

namespace DbarRegularity

open Metric

/-- A uniform radius of non-vanishing. Let `Z` be a compact subset of a topological space `X`, `r > 0`,
and let `Φ : X × E → F` be continuous on `Z × B(0, r)` with `Φ (z, 0) ≠ 0` for `z ∈ Z`. Then there is
`0 < δ < r` such that `Φ (z, v) ≠ 0` for all `z ∈ Z` and `‖v‖ ≤ δ`. -/
theorem exists_pos_forall_norm_le_ne_zero_of_continuousOn {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (Z : Set X) (hZ : IsCompact Z) (r : ℝ)
    (hr : 0 < r) (Φ : X × E → F) (hΦ : ContinuousOn Φ (Z ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ Z, Φ (z, 0) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ z ∈ Z, ∀ v : E, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 := by
  sorry

end DbarRegularity
