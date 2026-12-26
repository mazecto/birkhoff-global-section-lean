import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Regularity of a cut-off map on the closed upper half-plane. Let `x₀` be real, `r > 0`, and let
`f` be `C¹` on `B(x₀, r) ∩ {Im z ≥ 0}` (up to the real axis), and `β` a real `C¹` function with
`tsupport β ⊆ B(x₀, r)`. Then `β f` has compact support, is continuous on `{Im z ≥ 0}`, is `C¹` on
`{Im z > 0}`, and each directional derivative `D(β f)(·) e` lies in `L^q` of `{Im z > 0}` for every
exponent `q`. -/
theorem cutoff_regular_halfPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℝ≥0∞) (x₀ r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ 1 f (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (β : ℂ → ℝ) (hβ : ContDiff ℝ 1 β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r) :
    HasCompactSupport (fun z => β z • f z) ∧
      ContinuousOn (fun z => β z • f z) {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ 1 (fun z => β z • f z) {z : ℂ | 0 < z.im} ∧
      ∀ e : ℂ, MemLp (fun z => fderiv ℝ (fun y => β y • f y) z e) q
        (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end FiniteEnergyPlane
