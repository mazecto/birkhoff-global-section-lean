import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope



namespace FiniteEnergyPlane

open Filter Topology

theorem fderivWithin_one_mem_of_eventually_real_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E) (S : Set ℂ)
    (x : ℝ) (hd : DifferentiableWithinAt ℝ u S (x : ℂ))
    (hS : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S ∧ u (t : ℂ) ∈ L) :
    fderivWithin ℝ u S (x : ℂ) 1 ∈ L := by
  obtain ⟨V, hV, hVS⟩ := hS.exists_mem
  have hmaps : Set.MapsTo (fun t : ℝ => (t : ℂ)) V S := fun t ht => (hVS t ht).1
  have hc : HasFDerivWithinAt (fun t : ℝ => u (t : ℂ))
      ((fderivWithin ℝ u S (x : ℂ)).comp Complex.ofRealCLM) V x :=
    hd.hasFDerivWithinAt.comp x Complex.ofRealCLM.hasFDerivWithinAt hmaps
  have hder : HasDerivAt (fun t : ℝ => u (t : ℂ)) (fderivWithin ℝ u S (x : ℂ) 1) x := by
    have := (hc.hasFDerivAt hV).hasDerivAt
    simpa using this
  have hsl := hasDerivAt_iff_tendsto_slope.1 hder
  refine hLc.mem_of_tendsto hsl ?_
  have hev : ∀ᶠ t in 𝓝[≠] x, t ∈ V := nhdsWithin_le_nhds hV
  filter_upwards [hev] with t ht
  rw [slope_def_module]
  exact L.smul_mem _ (L.sub_mem (hVS t ht).2 (hVS x (mem_of_mem_nhds hV)).2)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E) (S : Set ℂ)
    (x : ℝ) (hd : DifferentiableWithinAt ℝ u S (x : ℂ))
    (hS : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S ∧ u (t : ℂ) ∈ L) :
    fderivWithin ℝ u S (x : ℂ) 1 ∈ L :=
  fderivWithin_one_mem_of_eventually_real_aux L hLc u S x hd hS
