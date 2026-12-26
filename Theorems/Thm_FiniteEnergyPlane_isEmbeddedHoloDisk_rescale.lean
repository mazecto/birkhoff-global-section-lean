import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

section




/-! Rescaling the parameter disk of a spanning disk. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem isEmbeddedHoloDisk_rescale_proof (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 r) u c) (s : ℝ) (h1s : 1 ≤ s) (hrs : r ≤ s) (hsρ : s < ρ) :
    IsEmbeddedDisk H (fun z => e ((s : ℂ) * z)) (ρ / s) ∧
      HasNicelyEllipticPoint (fun z => e ((s : ℂ) * z)) (z₀ / s) (ρ / s) ∧
      IsEmbeddedHoloDisk H J (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u ∧
      HasDiskBoundary (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u (fun t => c t / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos h1s
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hmul : ∀ z : ℂ, (s : ℂ) * z = s • z := fun z => (Complex.real_smul).symm
  have hnorm : ∀ z : ℂ, ‖(s : ℂ) * z‖ = s * ‖z‖ := by
    intro z; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  -- derivative of a rescaled map
  have hD : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (z : ℂ),
      DifferentiableAt ℝ f ((s : ℂ) * z) →
      HasFDerivAt (fun z => f ((s : ℂ) * z)) (s • fderiv ℝ f ((s : ℂ) * z)) z := by
    intro F _ _ f z hf
    have hl : HasFDerivAt (fun z : ℂ => (s : ℂ) * z) (s • ContinuousLinearMap.id ℝ ℂ) z := by
      rw [show (fun z : ℂ => (s : ℂ) * z) = fun z => s • z from funext hmul]
      exact (hasFDerivAt_id (𝕜 := ℝ) z).const_smul s
    refine (hf.hasFDerivAt.comp z hl).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hed : ∀ z, DifferentiableAt ℝ e z := fun z =>
    (he.1.differentiable (by simp)).differentiableAt
  -- the characteristic field rescales
  have hlv : ∀ x v : V 1, liouville x (s • v) = s * liouville x v := by
    intro x v
    simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    congr 1; funext k; ring
  have hchar : charField (fun z => e ((s : ℂ) * z)) = fun z => (s : ℂ) * charField e ((s : ℂ) * z) := by
    funext z
    have hf := (hD e z (hed _)).fderiv
    simp only [charField, ds, dt, hf, ContinuousLinearMap.smul_apply, hlv]
    apply Complex.ext <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact he.1.comp (contDiff_const.mul contDiff_id)
  · rw [lt_div_iff₀ hs0, one_mul]; exact hsρ
  · intro z hz
    apply he.2.2.1
    rw [mem_ball_zero_iff, hnorm]
    rw [mem_ball_zero_iff, lt_div_iff₀ hs0] at hz
    linarith
  · intro z hz w hw hzw
    have hz' : (s : ℂ) * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, hnorm]
      rw [mem_ball_zero_iff, lt_div_iff₀ hs0] at hz
      linarith
    have hw' : (s : ℂ) * w ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, hnorm]
      rw [mem_ball_zero_iff, lt_div_iff₀ hs0] at hw
      linarith
    have := he.2.2.2.1 hz' hw' hzw
    exact mul_left_cancel₀ hsC this
  · intro z hz
    have hz' : (s : ℂ) * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, hnorm]
      rw [mem_ball_zero_iff, lt_div_iff₀ hs0] at hz
      linarith
    rw [(hD e z (hed _)).fderiv]
    intro v w hvw
    simp only [ContinuousLinearMap.smul_apply] at hvw
    exact he.2.2.2.2 _ hz' (smul_right_injective _ hs0.ne' hvw)
  · obtain ⟨hz₀1, hzero, a, b, ha, hb, htr, hdet⟩ := hz₀
    have hz₀s : (s : ℂ) * (z₀ / s) = z₀ := by field_simp
    have hdiff : DifferentiableAt ℝ (charField e) z₀ := by
      by_contra h
      rw [fderiv_zero_of_not_differentiableAt h] at htr
      simp at htr
      linarith
    have hDc : fderiv ℝ (charField fun z => e ((s : ℂ) * z)) (z₀ / s) =
        (s * s) • fderiv ℝ (charField e) z₀ := by
      rw [hchar]
      have h1 := hD (charField e) (z₀ / s) (by rw [hz₀s]; exact hdiff)
      have h2 : HasFDerivAt (fun z => (s : ℂ) * charField e ((s : ℂ) * z))
          (s • (s • fderiv ℝ (charField e) ((s : ℂ) * (z₀ / s)))) (z₀ / s) := by
        rw [show (fun z => (s : ℂ) * charField e ((s : ℂ) * z)) =
          fun z => s • charField e ((s : ℂ) * z) from funext fun z => hmul _]
        exact h1.const_smul s
      rw [h2.fderiv, hz₀s, smul_smul]
    refine ⟨?_, ?_, s * s * a, s * s * b, by positivity, by positivity, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
        div_lt_one hs0]
      have := mem_ball_zero_iff.1 hz₀1
      linarith
    · intro z hz
      have hz' : (s : ℂ) * z ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, hnorm]
        rw [mem_ball_zero_iff, lt_div_iff₀ hs0] at hz
        linarith
      rw [hchar]
      simp only [mul_eq_zero, hsC, false_or]
      rw [hzero _ hz']
      constructor
      · intro h; rw [← h]; field_simp
      · intro h; rw [h, hz₀s]
    · rw [hDc, ContinuousLinearMap.coe_smul, map_smul, htr, smul_eq_mul]; ring
    · rw [hDc, ContinuousLinearMap.coe_smul, LinearMap.det_smul, hdet,
        Complex.finrank_real_complex]; ring
  · -- the boundary for the rescaled disk
    have hbd : HasDiskBoundary (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u
        (fun t => c t / s) := by
      obtain ⟨hcb, hw⟩ := hc
      refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
          div_lt_one hs0]
        have := mem_ball_zero_iff.1 (hcb t).1
        linarith
      · rw [(hcb t).2]; congr 1; field_simp
      · obtain ⟨hcont, hper, hne, θ, hθc, hθ, hθ1⟩ := hw
        refine ⟨?_, ?_, ?_, θ, hθc, ?_, hθ1⟩
        · exact (hcont.div_const (s : ℂ)).congr fun t => by simp [sub_div]
        · intro t
          have := hper t
          simp only at this ⊢
          rw [← sub_div, ← sub_div, this]
        · intro t
          simp only
          rw [← sub_div]
          exact div_ne_zero (hne t) hsC
        · intro t
          have h := hθ t
          simp only at h ⊢
          rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
          calc (c t - z₀) / (s : ℂ)
              = ((‖c t - z₀‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) / s := by rw [← h]
            _ = _ := by push_cast; ring
    obtain ⟨⟨hΓ, hsm, hne0, hhol, hE, -⟩, hemb⟩ := hu
    exact ⟨⟨hΓ, hsm, hne0, hhol, hE, _, hbd⟩, hemb⟩
  · obtain ⟨hcb, hw⟩ := hc
    refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
        div_lt_one hs0]
      have := mem_ball_zero_iff.1 (hcb t).1
      linarith
    · rw [(hcb t).2]; congr 1; field_simp
    · obtain ⟨hcont, hper, hne, θ, hθc, hθ, hθ1⟩ := hw
      refine ⟨?_, ?_, ?_, θ, hθc, ?_, hθ1⟩
      · exact (hcont.div_const (s : ℂ)).congr fun t => by simp [sub_div]
      · intro t
        have := hper t
        simp only at this ⊢
        rw [← sub_div, ← sub_div, this]
      · intro t
        simp only
        rw [← sub_div]
        exact div_ne_zero (hne t) hsC
      · intro t
        have h := hθ t
        simp only at h ⊢
        rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
        calc (c t - z₀) / (s : ℂ)
          = ((‖c t - z₀‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) / s := by rw [← h]
          _ = _ := by push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 r) u c) (s : ℝ) (h1s : 1 ≤ s) (hrs : r ≤ s) (hsρ : s < ρ) :
    IsEmbeddedDisk H (fun z => e ((s : ℂ) * z)) (ρ / s) ∧
      HasNicelyEllipticPoint (fun z => e ((s : ℂ) * z)) (z₀ / s) (ρ / s) ∧
      IsEmbeddedHoloDisk H J (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u ∧
      HasDiskBoundary (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u (fun t => c t / s) :=
  isEmbeddedHoloDisk_rescale_proof H J e ρ he z₀ hz₀ r u hu c hc s h1s hrs hsρ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rescaling the parameter disk of a spanning disk. Let `e` embed the disk of radius `ρ` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded
`J̃`-holomorphic disk with boundary loop `t ↦ e (c t)`, `c` in the disk of radius `r`, winding once around
`z₀`. For `s` with `1 ≤ s`, `r ≤ s` and `s < ρ`, the rescaled map `z ↦ e (s z)` embeds the disk of radius
`ρ / s` with the single positive nicely elliptic point `z₀ / s`, and `u` is an embedded `J̃`-holomorphic
disk for it with boundary loop `t ↦ e (s · (c t / s))`, `c / s` in the open unit disk, winding once around
`z₀ / s`. -/
theorem isEmbeddedHoloDisk_rescale (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 r) u c) (s : ℝ) (h1s : 1 ≤ s) (hrs : r ≤ s) (hsρ : s < ρ) :
    IsEmbeddedDisk H (fun z => e ((s : ℂ) * z)) (ρ / s) ∧
      HasNicelyEllipticPoint (fun z => e ((s : ℂ) * z)) (z₀ / s) (ρ / s) ∧
      IsEmbeddedHoloDisk H J (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u ∧
      HasDiskBoundary (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u (fun t => c t / s) := by
  first
  | exact _root_.solution H J e ρ he z₀ hz₀ r u hu c hc s h1s hrs hsρ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
