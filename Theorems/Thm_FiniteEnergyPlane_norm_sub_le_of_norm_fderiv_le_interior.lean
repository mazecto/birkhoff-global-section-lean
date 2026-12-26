import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology Set

private theorem norm_sub_le_of_norm_fderiv_le_interior_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (hf : ContinuousOn f s) (C : ℝ)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  intro x hx y hy
  obtain ⟨x₁, hx₁⟩ := hs'
  have hint : ∀ z ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • (x₁ - z) ∈ interior s := fun z hz t ht =>
    hs.add_smul_sub_mem_interior hz hx₁ ⟨ht.1, ht.2.le⟩
  have hpath : ∀ z ∈ s, Tendsto (fun t : ℝ => f (z + t • (x₁ - z))) (𝓝[>] 0) (𝓝 (f z)) := by
    intro z hz
    have h1 : Tendsto (fun t : ℝ => z + t • (x₁ - z)) (𝓝[>] 0) (𝓝[s] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => z + t • (x₁ - z)) (𝓝 0) (𝓝 (z + (0 : ℝ) • (x₁ - z))) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact interior_subset (hint z hz t ht)
    exact (hf z hz).tendsto.comp h1
  have hlhs : Tendsto (fun t : ℝ => ‖f (x + t • (x₁ - x)) - f (y + t • (x₁ - y))‖) (𝓝[>] 0)
      (𝓝 ‖f x - f y‖) := ((hpath x hx).sub (hpath y hy)).norm
  have hrhs : Tendsto (fun t : ℝ => C * ‖(x + t • (x₁ - x)) - (y + t • (x₁ - y))‖) (𝓝[>] 0)
      (𝓝 (C * ‖x - y‖)) := by
    have : Tendsto (fun t : ℝ => (x + t • (x₁ - x)) - (y + t • (x₁ - y))) (𝓝 0)
        (𝓝 ((x + (0 : ℝ) • (x₁ - x)) - (y + (0 : ℝ) • (x₁ - y)))) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        (continuous_const.add (continuous_id.smul continuous_const))).tendsto 0
    simp only [zero_smul, add_zero] at this
    exact (this.norm.const_mul C).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hc : Convex ℝ (interior s) := hs.interior
  have := hc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hd z hz).1) (fun z hz => (hd z hz).2)
    (hint y hy t ht) (hint x hx t ht)
  exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (hf : ContinuousOn f s) (C : ℝ)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_le_interior_aux f s hs hs' hf C hd

end

namespace FiniteEnergyPlane

/-- Lipschitz bound on a convex set from a derivative bound in its interior. Let `s` be convex with
nonempty interior and `f` continuous on `s`, differentiable at each interior point with `‖Df‖ ≤ C` there.
Then `‖f x - f y‖ ≤ C ‖x - y‖` for all `x, y ∈ s`. -/
theorem norm_sub_le_of_norm_fderiv_le_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (hf : ContinuousOn f s) (C : ℝ)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  first
  | exact _root_.solution f s hs hs' hf C hd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
