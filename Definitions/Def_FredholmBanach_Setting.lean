import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# The index of a Fredholm operator

N. Bourbaki, *Théories spectrales*, Chapitre III, § 3, n° 2–3 (pp. TS III.40–III.43).

Fredholm operators are Mathlib's `ContinuousLinearMap.IsFredholm`: `u : E →L[𝕜] F` is
Fredholm if it is a strict map with closed range of finite codimension whose kernel is
finite-dimensional and topologically complemented. For Banach spaces over `ℝ` or `ℂ` this
agrees with Bourbaki's Definition 1 (existence of a quasi-inverse modulo finite rank).

The index is `ind u = dim Ker u - dim Coker u`, with `Coker u = F ⧸ Im u`.
Bourbaki (TS III.43, formula (1)) uses the opposite sign, `dim Coker u - dim Ker u`.
-/

namespace FredholmBanach

noncomputable section

/-- The index `dim Ker u - dim (F ⧸ Im u)` of a continuous linear map. `Module.finrank` is `0`
on infinite-dimensional spaces, so the value is meaningful only for Fredholm `u`. -/
def index {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (u : E →L[𝕜] F) : ℤ :=
  (Module.finrank 𝕜 u.ker : ℤ) - (Module.finrank 𝕜 (F ⧸ u.range) : ℤ)

end

end FredholmBanach
