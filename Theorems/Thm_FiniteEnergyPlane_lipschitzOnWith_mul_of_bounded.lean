import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace FiniteEnergyPlane

open scoped NNReal

/-- On a set `s`, the product of two bounded Lipschitz maps into a normed ring is Lipschitz:
if `u`, `v` are `Kᵤ`-, `Kᵥ`-Lipschitz on `s` with `‖u‖ ≤ Mᵤ`, `‖v‖ ≤ Mᵥ` there, then `u * v` is
`(Mᵤ Kᵥ + Mᵥ Kᵤ)`-Lipschitz on `s`. -/
theorem lipschitzOnWith_mul_of_bounded {X R : Type*} [PseudoMetricSpace X]
    [NonUnitalSeminormedRing R] {u v : X → R} {s : Set X} {Ku Kv Mu Mv : ℝ≥0}
    (hu : LipschitzOnWith Ku u s) (hv : LipschitzOnWith Kv v s) (hMu : ∀ x ∈ s, ‖u x‖ ≤ Mu)
    (hMv : ∀ x ∈ s, ‖v x‖ ≤ Mv) :
    LipschitzOnWith (Mu * Kv + Mv * Ku) (fun x => u x * v x) s := by
  sorry

end FiniteEnergyPlane
