import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace FiniteEnergyPlane

open Metric

/-- Slices of a `C¹` one-parameter family are uniformly `C¹`-close to the time-zero slice. Let `K` be a
compact set of unique differentiability and `Φ` a `C¹` map on `(-ε, ε) × K`. For every `δ > 0` there is
`ε' ∈ (0, ε]` such that for `|τ| < ε'` and `z ∈ K` the values `Φ (τ, z)`, `Φ (0, z)` and the derivatives
within `K` of the slices `Φ (τ, ·)`, `Φ (0, ·)` at `z` are `δ`-close. -/
theorem exists_slice_close_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × E → F) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ K))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ τ ∈ Set.Ioo (-ε') ε', ∀ z ∈ K, ‖Φ (τ, z) - Φ (0, z)‖ ≤ δ ∧
      ‖fderivWithin ℝ (fun z => Φ (τ, z)) K z - fderivWithin ℝ (fun z => Φ (0, z)) K z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
