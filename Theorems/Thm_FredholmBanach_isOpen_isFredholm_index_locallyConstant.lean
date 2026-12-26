import Definitions.Def_FredholmBanach_Setting

namespace FredholmBanach

open Topology

/-- Bourbaki, *Théories spectrales*, III, § 4, n° 2, Théorème 1 (TS III.58): the set of Fredholm
operators is open in `L(E; F)`, and the index is locally constant on it. -/
theorem isOpen_isFredholm_index_locallyConstant {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    IsOpen {u : E →L[𝕜] F | u.IsFredholm} ∧
      ∀ u : E →L[𝕜] F, u.IsFredholm → ∀ᶠ v in 𝓝 u, index v = index u := by sorry

end FredholmBanach
