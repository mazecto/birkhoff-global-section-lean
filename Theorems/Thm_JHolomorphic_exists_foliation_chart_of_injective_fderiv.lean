import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

namespace JHolomorphic

open scoped ContDiff

/-- **From an immersed family of `J`-holomorphic discs to an adapted chart (dimension four).** Let `E` be
a real vector space of dimension four, `J : E → L(E, E)`, and `x₀ ∈ E` with `J(x₀)² = -1`. Let `f` be
`C^∞` on a neighbourhood `U` of `0` in `ℂ × ℂ`, with values in `O`, `f 0 = x₀`, `Df(0)` injective, and
`ζ ↦ f (ζ, w)` `J`-holomorphic for every `w`. Then there is a local diffeomorphism `Φ` from a
neighbourhood of `0` onto an open subset of `O` with `Φ 0 = x₀`, whose slices `ζ ↦ Φ (ζ, w)` are again
`J`-holomorphic and whose derivative at `0` is complex linear with respect to `J(x₀)`. -/
theorem exists_foliation_chart_of_injective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (x₀ : E) (hJ0 : ∀ v, J x₀ (J x₀ v) = -v)
    (f : ℂ × ℂ → E) (U : Set (ℂ × ℂ)) (hU : IsOpen U) (h0 : (0 : ℂ × ℂ) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = x₀) (hO : ∀ p ∈ U, f p ∈ O)
    (hinj : ∀ v, fderiv ℝ f 0 v = 0 → v = 0)
    (hol : ∀ p ∈ U, ∀ ζ : ℂ,
      fderiv ℝ f p (Complex.I * ζ, 0) = J (f p) (fderiv ℝ f p (ζ, 0))) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  sorry

end JHolomorphic
