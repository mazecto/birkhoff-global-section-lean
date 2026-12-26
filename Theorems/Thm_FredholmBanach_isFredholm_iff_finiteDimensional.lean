import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FredholmBanach_isClosed_range_of_finiteDimensional_coker
import Mathlib.Analysis.LocallyConvex.HahnBanach

section


open Topology

private theorem solution {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (u : E →L[𝕜] F) :
    u.IsFredholm ↔ FiniteDimensional 𝕜 u.ker ∧ FiniteDimensional 𝕜 (F ⧸ u.range) := by
  refine ⟨fun h => ⟨h.finite_ker, h.finite_coker⟩, fun ⟨hk, hc⟩ => ?_⟩
  obtain ⟨hcl, hst⟩ := FredholmBanach.isClosed_range_of_finiteDimensional_coker u hc
  exact
    { isStrictMap := hst
      isClosed_range := hcl
      finite_ker := hk
      finite_coker := hc
      closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional _ }

end

namespace FredholmBanach

open Topology

/-- Bourbaki, *Théories spectrales*, III, § 3, n° 5, Proposition 11 (TS III.52), for Banach
spaces: `u` is Fredholm if and only if its kernel and its cokernel `F ⧸ Im u` are
finite-dimensional. -/
theorem isFredholm_iff_finiteDimensional {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (u : E →L[𝕜] F) :
    u.IsFredholm ↔ FiniteDimensional 𝕜 u.ker ∧ FiniteDimensional 𝕜 (F ⧸ u.range) := by
  first
  | exact _root_.solution u
  | (apply _root_.solution <;> assumption)

end FredholmBanach
