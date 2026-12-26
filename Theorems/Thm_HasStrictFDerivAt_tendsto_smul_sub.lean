import Mathlib.Analysis.Calculus.FDeriv.Basic

open Filter Topology

/-- Rescaled differences under a strictly differentiable map: if `aₙ → p`, `bₙ → p` and
`cₙ • (aₙ - bₙ) → w`, then `cₙ • (g aₙ - g bₙ) → g'(p) w`. -/
theorem HasStrictFDerivAt.tendsto_smul_sub {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {g' : E →L[ℝ] F} {p : E} (hg : HasStrictFDerivAt g g' p)
    {a b : ι → E} {c : ι → ℝ} {w : E} (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (hw : Tendsto (fun n => c n • (a n - b n)) l (𝓝 w)) :
    Tendsto (fun n => c n • (g (a n) - g (b n))) l (𝓝 (g' w)) := by sorry
