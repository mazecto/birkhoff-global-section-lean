import Mathlib.Analysis.Calculus.FDeriv.Basic

section


open Filter Topology
open Filter Topology Asymptotics

private theorem hasStrictFDerivAt_tendsto_smul_sub_aux {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {g' : E →L[ℝ] F} {p : E} (hg : HasStrictFDerivAt g g' p)
    {a b : ι → E} {c : ι → ℝ} {w : E} (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (hw : Tendsto (fun n => c n • (a n - b n)) l (𝓝 w)) :
    Tendsto (fun n => c n • (g (a n) - g (b n))) l (𝓝 (g' w)) := by
  have h := hg.isLittleO.comp_tendsto (ha.prodMk_nhds hb)
  have h1 : (fun n => c n • (g (a n) - g (b n) - g' (a n - b n))) =o[l] fun _ => (1 : ℝ) :=
    ((isBigO_refl c l).smul_isLittleO h).trans_isBigO (hw.isBigO_one ℝ)
  have h2 := ((isLittleO_one_iff ℝ).1 h1).add ((g'.continuous.tendsto w).comp hw)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, map_smul]
  module

open HasStrictFDerivAt

private theorem solution {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {g' : E →L[ℝ] F} {p : E} (hg : HasStrictFDerivAt g g' p)
    {a b : ι → E} {c : ι → ℝ} {w : E} (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (hw : Tendsto (fun n => c n • (a n - b n)) l (𝓝 w)) :
    Tendsto (fun n => c n • (g (a n) - g (b n))) l (𝓝 (g' w)) :=
  hasStrictFDerivAt_tendsto_smul_sub_aux hg ha hb hw

end

open Filter Topology

/-- Rescaled differences under a strictly differentiable map: if `aₙ → p`, `bₙ → p` and
`cₙ • (aₙ - bₙ) → w`, then `cₙ • (g aₙ - g bₙ) → g'(p) w`. -/
theorem HasStrictFDerivAt.tendsto_smul_sub {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {g' : E →L[ℝ] F} {p : E} (hg : HasStrictFDerivAt g g' p)
    {a b : ι → E} {c : ι → ℝ} {w : E} (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (hw : Tendsto (fun n => c n • (a n - b n)) l (𝓝 w)) :
    Tendsto (fun n => c n • (g (a n) - g (b n))) l (𝓝 (g' w)) := by
  first
  | exact _root_.solution hg ha hb hw
  | (apply _root_.solution <;> assumption)
