import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

section




namespace FiniteEnergyPlane

open Filter Topology

private theorem fderivWithin_one_mem_of_eventually_real_aux {E : Type*} [NormedAddCommGroup E]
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

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E) (S : Set ℂ)
    (x : ℝ) (hd : DifferentiableWithinAt ℝ u S (x : ℂ))
    (hS : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S ∧ u (t : ℂ) ∈ L) :
    fderivWithin ℝ u S (x : ℂ) 1 ∈ L :=
  fderivWithin_one_mem_of_eventually_real_aux L hLc u S x hd hS

end

namespace FiniteEnergyPlane

open Filter Topology

/-- Real-direction derivative of a map that takes values in a closed subspace along the real axis.
Let `u : ℂ → E`, `S ⊆ ℂ`, `x ∈ ℝ`, and `L` a closed subspace of `E`. If `u` is differentiable
within `S` at `x` and, for all real `t` near `x`, `t ∈ S` and `u t ∈ L`, then the derivative of `u`
within `S` at `x` maps `1` into `L`. -/
theorem fderivWithin_one_mem_of_eventually_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E) (S : Set ℂ)
    (x : ℝ) (hd : DifferentiableWithinAt ℝ u S (x : ℂ))
    (hS : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S ∧ u (t : ℂ) ∈ L) :
    fderivWithin ℝ u S (x : ℂ) 1 ∈ L := by
  first
  | exact _root_.solution L hLc u S x hd hS
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
