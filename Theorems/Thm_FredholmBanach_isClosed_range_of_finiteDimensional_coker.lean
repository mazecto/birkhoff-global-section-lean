import Definitions.Def_FredholmBanach_Setting

namespace FredholmBanach

open Topology

/-- Bourbaki, *Théories spectrales*, III, § 3, n° 5, Lemme 6 (TS III.52), for Banach spaces:
if the range of `u` has finite codimension, then it is closed and `u` is a strict map. -/
theorem isClosed_range_of_finiteDimensional_coker {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (u : E →L[𝕜] F) (hu : FiniteDimensional 𝕜 (F ⧸ u.range)) :
    IsClosed (u.range : Set F) ∧ IsStrictMap u := by sorry

end FredholmBanach
