import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped NNReal

/-- A globally Lipschitz real function on `ℂ` has its pointwise partial derivatives
`fderiv ℝ f z 1`, `fderiv ℝ f z i` as weak partial derivatives on `ℂ`. -/
theorem hasWeakPartialsOn_univ_of_lipschitzWith {f : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasWeakPartialsOn Set.univ f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) := by
  sorry

end JHolomorphic
