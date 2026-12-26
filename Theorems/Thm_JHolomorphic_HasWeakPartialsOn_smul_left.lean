import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Product rule for weak partial derivatives with a real `C¹` factor: if `w` has weak partials
`wₛ`, `wₜ` on the open set `U`, all integrable on compact subsets of `U`, and `β : ℂ → ℝ` is `C¹`,
then `β • w` has weak partials `(∂ₛβ) w + β wₛ` and `(∂ₜβ) w + β wₜ` on `U`. -/
theorem HasWeakPartialsOn.smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {β : ℂ → ℝ} (hβ : ContDiff ℝ 1 β)
    {w ws wt : ℂ → E} (hw : HasWeakPartialsOn U w ws wt)
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn w K ∧ IntegrableOn ws K ∧ IntegrableOn wt K) :
    HasWeakPartialsOn U (fun z => β z • w z) (fun z => fderiv ℝ β z 1 • w z + β z • ws z)
      (fun z => fderiv ℝ β z Complex.I • w z + β z • wt z) := by
  sorry

end JHolomorphic
