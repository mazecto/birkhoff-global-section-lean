import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace FiniteEnergyPlane

open Metric Complex
open scoped Real NNReal ContDiff

/-- Let `φ : ℝ → ℂ` be `C¹`, `1`-periodic and nowhere zero. The map
`a z = φ(arg z / 2π) / conj (φ(arg z / 2π))` is `C¹` on `ℂ \ {0}`, has modulus one everywhere,
and is Lipschitz outside the open unit disk. -/
theorem phase_contDiffOn_lipschitzOnWith (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) :
    ContDiffOn ℝ 1 (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π))))
        {0}ᶜ ∧
      (∀ z : ℂ, ‖φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))‖ = 1) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))) (ball 0 1)ᶜ := by
  sorry

end FiniteEnergyPlane
