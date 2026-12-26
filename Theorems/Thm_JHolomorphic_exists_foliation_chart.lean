import Definitions.Def_JHolomorphic_Setting
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Smooth coordinates `(ζ, w)` near a point of an almost complex 4-manifold in which the discs
`w = const` are pseudoholomorphic. -/
theorem exists_foliation_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (x₀ : E) (hx₀ : x₀ ∈ O) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  sorry

end JHolomorphic
