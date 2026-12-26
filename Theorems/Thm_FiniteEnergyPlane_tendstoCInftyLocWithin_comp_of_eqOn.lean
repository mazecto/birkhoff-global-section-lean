import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `C^∞_loc` convergence up to the boundary is preserved under a smooth change of variables. Let `D ⊆ ℂ` be a set
of unique differentiability and `N`, `N'` closed. Let `u n` and `v` be smooth on `D \ N`, with `u n → v` in
`C^∞_loc` on `D \ N` (derivatives within `D`), and let `f` be smooth on `D \ N'` with values in `D \ N`. If
`g = v ∘ f` on `D \ N'`, then `u n ∘ f → g` in `C^∞_loc` on `D \ N'`. -/
theorem tendstoCInftyLocWithin_comp_of_eqOn (u : ℕ → ℂ → V 1) (v g : ℂ → V 1) (f : ℂ → ℂ)
    (D N N' : Set ℂ) (hD : UniqueDiffOn ℝ D) (hN : IsClosed N) (hN' : IsClosed N')
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (D \ N)) (hv : ContDiffOn ℝ ∞ v (D \ N))
    (hf : ContDiffOn ℝ ∞ f (D \ N')) (hmap : Set.MapsTo f (D \ N') (D \ N))
    (hg : ∀ z ∈ D \ N', g z = v (f z)) (h : TendstoCInftyLocWithin u v D N) :
    TendstoCInftyLocWithin (fun n z => u n (f z)) g D N' := by
  sorry

end FiniteEnergyPlane
