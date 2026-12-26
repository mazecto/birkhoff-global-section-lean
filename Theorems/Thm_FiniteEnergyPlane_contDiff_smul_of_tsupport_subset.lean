import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- A cutoff times a map that is smooth only on an open set. Let `χ : E → ℝ` be `C^n` with
`tsupport χ ⊆ W`, where `W` is open, and let `h : E → G` be `C^n` on `W`. Then `x ↦ χ x • h x` is
`C^n` on all of `E`. -/
theorem contDiff_smul_of_tsupport_subset {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {W : Set E} (hW : IsOpen W)
    {χ : E → ℝ} {h : E → G} (hχ : ContDiff ℝ n χ) (hχW : tsupport χ ⊆ W)
    (hh : ContDiffOn ℝ n h W) : ContDiff ℝ n (fun x => χ x • h x) := by
  sorry

end FiniteEnergyPlane
