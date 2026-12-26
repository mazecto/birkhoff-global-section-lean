import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- The constant loop `S∞ ≡ π · Id` on `ℝ^{2m}` is a loop of symmetric matrices whose asymptotic
operator `-J₀ ∂ₜ - π` is nondegenerate. -/
theorem isNondegenerate_pi_smul_one (m : ℕ) :
    IsSymLoop (fun _ : ℝ => Real.pi • (1 : Mat m)) ∧
      IsNondegenerate (fun _ : ℝ => Real.pi • (1 : Mat m)) := by
  sorry

end CauchyRiemannIndex
