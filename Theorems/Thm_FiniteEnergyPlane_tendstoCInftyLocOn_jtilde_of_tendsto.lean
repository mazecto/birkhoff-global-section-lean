import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- `C^∞_loc` convergence of the symplectization structures of a smooth family. Let `S = H⁻¹(1)` be
strictly star-shaped and `J : Λ → (V n → End(V n))` jointly smooth, with `J p₀` a compatible complex
structure on `ξ`. If `p k → p₀`, then `J̃_{J (p k)} → J̃_{J p₀}` in `C^∞_loc` on `V n \ {0}`. -/
theorem tendstoCInftyLocOn_jtilde_of_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2))
    (p₀ : Λ) (hJ₀ : IsCompatibleXiStructure H (J p₀)) (p : ℕ → Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (J (p k))) (Jtilde H (J p₀))
      {y : V n | y ≠ 0} := by
  sorry

end FiniteEnergyPlane
