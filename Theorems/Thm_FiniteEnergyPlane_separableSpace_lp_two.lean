import Mathlib

section


open TopologicalSpace Set Filter

/-! Separability of real `ℓ²` over a countable index set. -/


namespace FiniteEnergyPlane

private theorem pfa_separableSpace_lp_two (I : Type) [Countable I] :
    SeparableSpace (lp (fun _ : I => ℝ) 2) := by
  classical
  rw [← isSeparable_univ_iff]
  have hS : IsSeparable (Submodule.span ℝ (Set.range fun i : I => lp.single 2 i (1:ℝ)) :
      Set (lp (fun _ : I => ℝ) 2)) :=
    (Set.countable_range _).isSeparable.span
  refine hS.closure.mono fun f _ => ?_
  have hf := lp.hasSum_single (E := fun _ : I => ℝ) (p := 2) ENNReal.ofNat_ne_top f
  refine mem_closure_of_tendsto hf (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have : (lp.single 2 i (f i : ℝ) : lp (fun _ : I => ℝ) 2) = (f i : ℝ) • lp.single 2 i (1:ℝ) := by
    ext j
    simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp_all
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (I : Type) [Countable I] :
    TopologicalSpace.SeparableSpace (lp (fun _ : I => ℝ) 2) :=
  pfa_separableSpace_lp_two I

end

namespace FiniteEnergyPlane

/-- The real Hilbert sequence space `ℓ²(I)` over a countable index set `I` is separable. -/
theorem separableSpace_lp_two (I : Type) [Countable I] :
    TopologicalSpace.SeparableSpace (lp (fun _ : I => ℝ) 2) := by
  first
  | exact _root_.solution I
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
