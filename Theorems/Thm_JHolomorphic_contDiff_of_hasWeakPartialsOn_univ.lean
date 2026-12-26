import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory

/-- Let `p > 2`. If `v : ℂ → E` is continuous and has weak partial derivatives `vₛ`, `vₜ` on `ℂ`
which have compact support, lie in `L^p(ℂ)` and themselves have weak partial derivatives on `ℂ`
in `L^p(ℂ)`, then `v` is `C¹`. -/
theorem contDiff_of_hasWeakPartialsOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    {v vs vt vss vst vts vtt : ℂ → E} (hv : Continuous v)
    (hvsc : HasCompactSupport vs) (hvtc : HasCompactSupport vt)
    (h1 : HasWeakPartialsOn Set.univ v vs vt) (h2 : HasWeakPartialsOn Set.univ vs vss vst)
    (h3 : HasWeakPartialsOn Set.univ vt vts vtt)
    (hs : MemLp vs (ENNReal.ofReal p) volume) (ht : MemLp vt (ENNReal.ofReal p) volume)
    (hss : MemLp vss (ENNReal.ofReal p) volume) (hst : MemLp vst (ENNReal.ofReal p) volume)
    (hts : MemLp vts (ENNReal.ofReal p) volume) (htt : MemLp vtt (ENNReal.ofReal p) volume) :
    ContDiff ℝ 1 v := by
  sorry

end JHolomorphic
