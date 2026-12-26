import Mathlib

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem stg_anti {A : ℂ →L[ℝ] ℂ} (hd : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0) : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖A v‖ := by
  have hk := (LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  obtain ⟨C, hC, h⟩ := LinearMap.exists_antilipschitzWith (A : ℂ →ₗ[ℝ] ℂ) hk
  have hC' : (0 : ℝ) < C := hC
  refine ⟨(C : ℝ)⁻¹, inv_pos.2 hC', fun v => ?_⟩
  have := h.le_mul_dist v 0
  simp only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] at this
  rw [inv_mul_le_iff₀ hC']; exact this

/-- Zeros of a `C¹`-close field are not more numerous. -/
private theorem stg_count (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∃ ε > 0, ∀ Y : ℂ → ℂ, ContDiff ℝ 1 Y → (∀ z ∈ closure U, ‖Y z - X z‖ ≤ ε) →
      (∀ z ∈ closure U, ‖fderiv ℝ Y z - fderiv ℝ X z‖ ≤ ε) →
      {z | z ∈ U ∧ Y z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard := by
  classical
  set Z := {z | z ∈ U ∧ X z = 0} with hZ
  by_cases hfin : Z.Finite
  swap
  · exact ⟨1, one_pos, fun Y _ _ _ => by rw [Set.Infinite.encard_eq hfin]; exact le_top⟩
  have hloc : ∀ z ∈ Z, ∃ δ > 0, ∃ s > 0, ball z s ⊆ U ∧ ∀ Y : ℂ → ℂ, ContDiff ℝ 1 Y →
      (∀ w ∈ closure U, ‖fderiv ℝ Y w - fderiv ℝ X w‖ ≤ δ) → InjOn Y (ball z s) := by
    intro z hz
    obtain ⟨c, hc, hA⟩ := stg_anti (hnd z hz.1 hz.2)
    have h1 : ∀ᶠ w in 𝓝 z, ‖fderiv ℝ X w - fderiv ℝ X z‖ < c / 4 := by
      have := (hX.continuous_fderiv one_ne_zero).tendsto z
      have := Metric.tendsto_nhds.1 this (c / 4) (by positivity)
      simpa [dist_eq_norm] using this
    obtain ⟨s, hs, hsb⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (hU.mem_nhds hz.1))
    refine ⟨c / 4, by positivity, s, hs, fun w hw => (hsb hw).2, fun Y hY hYX w hw w' hw' he => ?_⟩
    have h2 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := ball z s) (f := fun p => Y p - fderiv ℝ X z p)
      (f' := fun p => fderiv ℝ Y p - fderiv ℝ X z) (C := c / 2) (x := w) (y := w') (fun p _ =>
        (((hY.differentiable one_ne_zero p).hasFDerivAt).sub (fderiv ℝ X z).hasFDerivAt).hasFDerivWithinAt) (fun p hp => by
        have a1 := hYX p (subset_closure (hsb hp).2)
        have a2 : ‖fderiv ℝ X p - fderiv ℝ X z‖ < c / 4 := (hsb hp).1
        calc _ = ‖(fderiv ℝ Y p - fderiv ℝ X p) + (fderiv ℝ X p - fderiv ℝ X z)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ ≤ _ := by linarith) (convex_ball z s) hw hw'
    have h3 : Y w' - fderiv ℝ X z w' - (Y w - fderiv ℝ X z w) = -(fderiv ℝ X z (w' - w)) := by rw [he, map_sub]; abel
    rw [h3, norm_neg] at h2
    have h4 := (hA (w' - w)).trans h2
    have h5 : ‖w' - w‖ = 0 := by nlinarith [norm_nonneg (w' - w)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm
  choose! δ hδ s hs hsU hinj using hloc
  obtain ⟨m, hm, hmX⟩ : ∃ m > 0, ∀ w ∈ closure U \ ⋃ z ∈ Z, ball z (s z), m ≤ ‖X w‖ := by
    have hK : IsCompact (closure U \ ⋃ z ∈ Z, ball z (s z)) := hUc.diff (isOpen_biUnion fun z _ => isOpen_ball)
    rcases (closure U \ ⋃ z ∈ Z, ball z (s z)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn h hX.continuous.norm.continuousOn
      refine ⟨‖X w‖, norm_pos_iff.2 fun h0 => ?_, fun y hy => hmin hy⟩
      by_cases hwU : w ∈ U
      · exact hw.2 (mem_biUnion (show w ∈ Z from ⟨hwU, h0⟩) (mem_ball_self (hs w ⟨hwU, h0⟩)))
      · exact hfr w ⟨hw.1, fun h => hwU (interior_subset h)⟩ h0
  obtain ⟨d, hd, hdδ⟩ : ∃ d > 0, ∀ z ∈ Z, d ≤ δ z := by
    rcases Z.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image Z δ hfin h
      exact ⟨δ z, hδ z hz, hmin⟩
  refine ⟨min d (m / 2), lt_min hd (by positivity), fun Y hY h0 h1 => ?_⟩
  have h3 : ∀ w ∈ {z | z ∈ U ∧ Y z = 0}, ∃ z ∈ Z, w ∈ ball z (s z) := fun w hw => by
    by_contra hcon
    push Not at hcon
    have a1 := hmX w ⟨subset_closure hw.1, fun h => by
      obtain ⟨z, hz, h4⟩ := mem_iUnion₂.1 h
      exact hcon z hz h4⟩
    have a2 := h0 w (subset_closure hw.1)
    rw [hw.2, zero_sub, norm_neg] at a2
    have := min_le_right d (m / 2)
    linarith
  choose! f hf hfB using h3
  refine Set.encard_le_encard_of_injOn (f := f) (fun w hw => hf w hw) fun w hw w' hw' h4 => ?_
  exact hinj (f w) (hf w hw) Y hY (fun p hp => (h1 p hp).trans ((min_le_left _ _).trans (hdδ _ (hf w hw)))) (hfB w hw)
    (by rw [h4]; exact hfB w' hw') (hw.2.trans hw'.2.symm)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∃ ε > 0, ∀ Y : ℂ → ℂ, ContDiff ℝ 1 Y → (∀ z ∈ closure U, ‖Y z - X z‖ ≤ ε) →
      (∀ z ∈ closure U, ‖fderiv ℝ Y z - fderiv ℝ X z‖ ≤ ε) →
      {z | z ∈ U ∧ Y z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard :=
  stg_count X hX U hU hUc hfr hnd

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- `C¹`-small perturbations do not increase the number of nondegenerate zeros. Let `X` be a `C¹` planar field and `U` an open set with compact closure such that `X` has no zeros
on the frontier of `U` and only nondegenerate zeros in `U`. Every field that is `C¹`-close to `X` on the closure of `U` has at most as many zeros in `U` as `X`. -/
theorem exists_pos_encard_zeros_le_of_norm_sub_le (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∃ ε > 0, ∀ Y : ℂ → ℂ, ContDiff ℝ 1 Y → (∀ z ∈ closure U, ‖Y z - X z‖ ≤ ε) →
      (∀ z ∈ closure U, ‖fderiv ℝ Y z - fderiv ℝ X z‖ ≤ ε) →
      {z | z ∈ U ∧ Y z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard := by
  first
  | exact _root_.solution X hX U hU hUc hfr hnd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
