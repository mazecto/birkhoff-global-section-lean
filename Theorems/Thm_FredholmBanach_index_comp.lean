import Definitions.Def_FredholmBanach_Setting
import Mathlib.Algebra.Module.LinearMap.Index

section


open Topology

private theorem solution {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {u : E →L[𝕜] F} {v : F →L[𝕜] G} (hu : u.IsFredholm) (hv : v.IsFredholm) :
    FredholmBanach.index (v.comp u) = FredholmBanach.index v + FredholmBanach.index u := by
  haveI : FiniteDimensional 𝕜 (LinearMap.ker (u : E →ₗ[𝕜] F)) := hu.finite_ker
  haveI : FiniteDimensional 𝕜 (LinearMap.ker (v : F →ₗ[𝕜] G)) := hv.finite_ker
  haveI : FiniteDimensional 𝕜 (F ⧸ LinearMap.range (u : E →ₗ[𝕜] F)) := hu.finite_coker
  haveI : FiniteDimensional 𝕜 (G ⧸ LinearMap.range (v : F →ₗ[𝕜] G)) := hv.finite_coker
  -- the Banach-space index is, by definition, the algebraic index of the underlying linear map
  exact LinearMap.index_comp (f := (u : E →ₗ[𝕜] F)) (v : F →ₗ[𝕜] G)

end

namespace FredholmBanach

open Topology

/-- Bourbaki, *Théories spectrales*, III, § 3, n° 3, formula (2) (TS III.43): the index is
additive under composition, `ind (v ∘ u) = ind v + ind u`. -/
theorem index_comp {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {u : E →L[𝕜] F} {v : F →L[𝕜] G} (hu : u.IsFredholm) (hv : v.IsFredholm) :
    index (v.comp u) = index v + index u := by
  first
  | exact _root_.solution hu hv
  | (apply _root_.solution <;> assumption)

end FredholmBanach
