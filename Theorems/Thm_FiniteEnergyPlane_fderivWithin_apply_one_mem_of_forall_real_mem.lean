import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

section




namespace FiniteEnergyPlane

open Metric Filter Topology Set

private theorem fderivWithin_apply_one_mem_of_forall_real_mem_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E) (s : Set ℂ) (u : ℂ → E)
    (x r : ℝ) (hr : 0 < r) (hs : ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ s)
    (hd : DifferentiableWithinAt ℝ u s x)
    (hL : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → u t ∈ L) :
    fderivWithin ℝ u s x 1 ∈ L := by
  set D := fderivWithin ℝ u s x with hD
  set γ : ℝ → ℂ := fun t => (x : ℂ) + (t : ℂ) with hγdef
  have hγ0 : γ 0 = x := by simp [hγdef]
  have hγt : ∀ t : ℝ, γ t = ((x + t : ℝ) : ℂ) := fun t => by simp [hγdef]
  have hγd : HasDerivAt γ 1 0 := by
    have h := (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).const_add (x : ℂ)
    simpa [hγdef] using h
  have hmem : ∀ t : ℝ, |t| < r → γ t ∈ ball (x : ℂ) r := by
    intro t ht
    rw [hγt, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, add_sub_cancel_left]
    exact ht
  have hpre : γ ⁻¹' s ∈ 𝓝 (0 : ℝ) := by
    refine Filter.mem_of_superset (Ioo_mem_nhds (show -r < 0 by linarith) hr) ?_
    intro t ht
    refine hs ⟨hmem t (abs_lt.2 ⟨ht.1, ht.2⟩), ?_⟩
    show 0 ≤ (γ t).im
    rw [hγt, Complex.ofReal_im]
  have h1 : HasFDerivWithinAt u D s (γ 0) := by rw [hγ0]; exact hd.hasFDerivWithinAt
  have h2 : HasDerivWithinAt (u ∘ γ) (D 1) (γ ⁻¹' s) 0 :=
    h1.comp_hasDerivWithinAt (0 : ℝ) hγd.hasDerivWithinAt (mapsTo_preimage γ s)
  have h3 : HasDerivAt (u ∘ γ) (D 1) 0 := h2.hasDerivAt hpre
  have htend := (hasDerivAt_iff_tendsto_slope_zero.1 h3)
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • ((u ∘ γ) (0 + t) - (u ∘ γ) 0) ∈ L := by
    have hb : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < r := by
      have := Ioo_mem_nhds (show -r < 0 by linarith) hr
      filter_upwards [this] with t ht
      exact abs_lt.2 ⟨ht.1, ht.2⟩
    filter_upwards [nhdsWithin_le_nhds hb] with t ht
    refine L.smul_mem _ (L.sub_mem ?_ ?_)
    · rw [zero_add, Function.comp_apply, hγt]
      exact hL _ (by rw [← hγt]; exact hmem t ht)
    · rw [Function.comp_apply, hγ0]
      exact hL x (mem_ball_self hr)
  exact L.closed_of_finiteDimensional.mem_of_tendsto htend hev

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E) (s : Set ℂ) (u : ℂ → E)
    (x r : ℝ) (hr : 0 < r) (hs : ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ s)
    (hd : DifferentiableWithinAt ℝ u s x)
    (hL : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → u t ∈ L) :
    fderivWithin ℝ u s x 1 ∈ L :=
  fderivWithin_apply_one_mem_of_forall_real_mem_aux L s u x r hr hs hd hL

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Tangential derivatives at the real axis stay in the boundary subspace. Let `L` be a subspace of
a finite-dimensional real vector space `E`, `x, r` real with `r > 0`, `s ⊆ ℂ` a set containing
`B(x, r) ∩ {Im z ≥ 0}`, and `u` differentiable within `s` at `x` with `u(t) ∈ L` for every real
`t ∈ B(x, r)`. Then the derivative of `u` within `s` at `x`, applied to `1`, lies in `L`. -/
theorem fderivWithin_apply_one_mem_of_forall_real_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E) (s : Set ℂ) (u : ℂ → E)
    (x r : ℝ) (hr : 0 < r) (hs : ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ s)
    (hd : DifferentiableWithinAt ℝ u s x)
    (hL : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → u t ∈ L) :
    fderivWithin ℝ u s x 1 ∈ L := by
  first
  | exact _root_.solution L s u x r hr hs hd hL
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
