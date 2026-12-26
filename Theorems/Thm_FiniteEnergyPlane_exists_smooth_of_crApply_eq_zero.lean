import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For `p > 2` and a smooth `1`-periodic coefficient `M`, every `w ∈ W^{1,p}` with
`(∂ₛ + J₀ ∂ₜ + M) w = 0` a.e. has a smooth `1`-periodic representative `g` of its first component
that solves `(∂ₛ + J₀ ∂ₜ + M) g = 0` everywhere, with `∂ₛ g, ∂ₜ g ∈ L^p` on the cylinder. -/
theorem exists_smooth_of_crApply_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (M : ℝ × ℝ → Mat 1) (hM : ∀ i j, ContDiff ℝ ∞ (fun x : ℝ × ℝ => M x i j))
    (hMper : ∀ s t : ℝ, M (s, t + 1) = M (s, t))
    (w : Triple 1 p) (hw : w ∈ W1p p 1) (h0 : crApply M w =ᵐ[cylMeasure] 0) :
    ∃ g : ℝ × ℝ → Vec 1, ContDiff ℝ ∞ g ∧ (∀ s t : ℝ, g (s, t + 1) = g (s, t)) ∧
      (w.1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] g ∧ (∀ x, crOp M g x = 0) ∧
      MemLp (partialS g) p cylMeasure ∧ MemLp (partialT g) p cylMeasure := by
  sorry

end FiniteEnergyPlane
