import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory MeasureTheory.Measure Set Metric Filter Function
open scoped Topology
set_option autoImplicit false

theorem MeasureTheory.integral_mul_fderiv_eq_neg_fderiv_mul_of_local_contDiff_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ]
    {f g : E → ℝ} {x : E} {r : ℝ}
    (hf : ∀ y ∈ closedBall x r, ContDiffAt ℝ 1 f y)
    (hg : ContDiff ℝ 1 g) (hgs : tsupport g ⊆ closedBall x r) (v : E) :
    (∫ y, g y * fderiv ℝ f y v ∂μ) = -(∫ y, f y * fderiv ℝ g y v ∂μ) := by sorry
