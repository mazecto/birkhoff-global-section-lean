import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

section




/-! Three-point normalization by automorphisms of the unit disk. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem exists_mobius_eq_three_points_aux (t₁ t₂ t₃ : ℝ) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃)
    (h₃₁ : t₃ < t₁ + 1) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧
      Complex.exp (α * Complex.I) * ((1 - a) / (1 - (starRingEnd ℂ) a * 1)) = ccwLoop 1 t₁ ∧
      Complex.exp (α * Complex.I) * ((Complex.I - a) / (1 - (starRingEnd ℂ) a * Complex.I)) =
        ccwLoop 1 t₂ ∧
      Complex.exp (α * Complex.I) * ((-1 - a) / (1 - (starRingEnd ℂ) a * (-1))) =
        ccwLoop 1 t₃ := by
  have hpi := Real.pi_pos
  have sinpos : ∀ x : ℝ, 0 < x → x < 1 → 0 < Real.sin (Real.pi * x) := fun x h0 h1 =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  -- the half-angle vectors
  let U : ℝ → ℂ := fun t => ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩
  have hU : ∀ t, ccwLoop 1 t = U t * U t := fun t => by
    have h2 : 2 * Real.pi * t = Real.pi * t + Real.pi * t := by ring
    rw [ccwLoop, h2]
    apply Complex.ext
    · simp only [Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re, U, Complex.mul_re,
        Real.cos_add]
    · simp only [Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_im, U, Complex.mul_im,
        Real.sin_add]; ring
  have hUn : ∀ t, U t * (starRingEnd ℂ) (U t) = 1 := fun t => by
    rw [Complex.mul_conj]
    have : Complex.normSq (U t) = 1 := by
      simp only [U, Complex.normSq_mk]
      linear_combination Real.cos_sq_add_sin_sq (Real.pi * t)
    rw [this]; simp
  have hU0 : ∀ t, (starRingEnd ℂ) (U t) ≠ 0 := fun t h => by
    have := hUn t; rw [h, mul_zero] at this; exact zero_ne_one this
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sin (Real.pi * (t₃ - t₂)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin (Real.pi * (t₂ - t₁)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sin (Real.pi * (t₃ - t₁)) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ sinpos _ (by linarith) (by linarith)
  have hs0 : 0 < s := hs ▸ sinpos _ (by linarith) (by linarith)
  have hm0 : 0 < m := hm ▸ sinpos _ (by linarith) (by linarith)
  have hrel : (r : ℂ) * U t₁ + s * U t₃ = m * U t₂ := by
    have e1 : Real.pi * (t₃ - t₂) = Real.pi * t₃ - Real.pi * t₂ := by ring
    have e2 : Real.pi * (t₂ - t₁) = Real.pi * t₂ - Real.pi * t₁ := by ring
    have e3 : Real.pi * (t₃ - t₁) = Real.pi * t₃ - Real.pi * t₁ := by ring
    rw [e1, Real.sin_sub] at hr
    rw [e2, Real.sin_sub] at hs
    rw [e3, Real.sin_sub] at hm
    apply Complex.ext
    · simp only [U, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      rw [hr, hs, hm]; ring
    · simp only [U, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      rw [hr, hs, hm]; ring
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (r * U t₁ - Complex.I * s * U t₃) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (r * U t₁ + Complex.I * s * U t₃) / 2 := ⟨_, rfl⟩
  have hpq : Complex.normSq p - Complex.normSq q = r * s * m := by
    rw [hm, show Real.pi * (t₃ - t₁) = Real.pi * t₃ - Real.pi * t₁ by ring, Real.sin_sub, hp, hq]
    simp only [Complex.normSq_apply, U, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hlt : Complex.normSq q < Complex.normSq p := by
    have : 0 < r * s * m := by positivity
    linarith
  have hp0 : p ≠ 0 := fun h => by
    rw [h, map_zero] at hlt; exact absurd hlt (not_lt.2 (Complex.normSq_nonneg q))
  have hcp0 : (starRingEnd ℂ) p ≠ 0 := (map_ne_zero _).2 hp0
  have hnorm : ‖q‖ < ‖p‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  -- the rotation factor
  have hα : Complex.exp ((Complex.arg (p / (starRingEnd ℂ) p) : ℂ) * Complex.I) =
      p / (starRingEnd ℂ) p := by
    have h1 : ‖p / (starRingEnd ℂ) p‖ = 1 := by
      rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 hp0)]
    have := Complex.norm_mul_exp_arg_mul_I (p / (starRingEnd ℂ) p)
    rwa [h1, Complex.ofReal_one, one_mul] at this
  -- the value at `z`
  have hval : ∀ z w : ℂ, (starRingEnd ℂ) q * z + (starRingEnd ℂ) p ≠ 0 →
      p * z + q = w * ((starRingEnd ℂ) q * z + (starRingEnd ℂ) p) →
      p / (starRingEnd ℂ) p * ((z - -q / p) / (1 - (starRingEnd ℂ) (-q / p) * z)) = w := by
    intro z w hd h
    have e1 : z - -q / p = (p * z + q) / p := by field_simp; ring
    have e2 : 1 - (starRingEnd ℂ) (-q / p) * z =
        ((starRingEnd ℂ) q * z + (starRingEnd ℂ) p) / (starRingEnd ℂ) p := by
      rw [map_div₀, map_neg]; field_simp; ring
    rw [e1, e2, h]
    field_simp
  have cU : ∀ t, U t = U t * U t * (starRingEnd ℂ) (U t) := fun t => by
    rw [mul_assoc, hUn, mul_one]
  have hcp : (starRingEnd ℂ) p =
      (r * (starRingEnd ℂ) (U t₁) + Complex.I * s * (starRingEnd ℂ) (U t₃)) / 2 := by
    rw [hp]; simp [map_ofNat]
  have hcq : (starRingEnd ℂ) q =
      (r * (starRingEnd ℂ) (U t₁) - Complex.I * s * (starRingEnd ℂ) (U t₃)) / 2 := by
    rw [hq]; simp [map_ofNat]; ring
  have hcrel : (r : ℂ) * (starRingEnd ℂ) (U t₁) + s * (starRingEnd ℂ) (U t₃) =
      m * (starRingEnd ℂ) (U t₂) := by
    have := congrArg (starRingEnd ℂ) hrel
    simpa using this
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hI2 : (1 + Complex.I) / 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h; norm_num at this
  refine ⟨-q / p, Complex.arg (p / (starRingEnd ℂ) p), ?_, ?_, ?_, ?_⟩
  · rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.2 hp0)]; exact hnorm
  · rw [hα]
    have hd : (starRingEnd ℂ) q * 1 + (starRingEnd ℂ) p = r * (starRingEnd ℂ) (U t₁) := by
      rw [hcp, hcq]; ring
    refine hval 1 _ (by rw [hd]; exact mul_ne_zero hrC (hU0 _)) ?_
    rw [hd, hU, hp, hq]
    linear_combination (r : ℂ) * cU t₁
  · rw [hα]
    have hd : (starRingEnd ℂ) q * Complex.I + (starRingEnd ℂ) p =
        (1 + Complex.I) / 2 * (m * (starRingEnd ℂ) (U t₂)) := by
      rw [hcp, hcq, ← hcrel]
      linear_combination (-(s : ℂ) * (starRingEnd ℂ) (U t₃) / 2) * Complex.I_sq
    refine hval Complex.I _ (by rw [hd]; exact mul_ne_zero hI2 (mul_ne_zero hmC (hU0 _))) ?_
    rw [hd, hU, hp, hq]
    linear_combination (-(s : ℂ) * U t₃ / 2) * Complex.I_sq + (1 + Complex.I) / 2 * hrel +
      (1 + Complex.I) / 2 * m * cU t₂
  · rw [hα]
    have hd : (starRingEnd ℂ) q * (-1) + (starRingEnd ℂ) p =
        Complex.I * (s * (starRingEnd ℂ) (U t₃)) := by
      rw [hcp, hcq]; ring
    refine hval (-1) _
      (by rw [hd]; exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero hsC (hU0 _))) ?_
    rw [hd, hU, hp, hq]
    linear_combination Complex.I * s * cU t₃

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (t₁ t₂ t₃ : ℝ) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃)
    (h₃₁ : t₃ < t₁ + 1) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧
      Complex.exp (α * Complex.I) * ((1 - a) / (1 - (starRingEnd ℂ) a * 1)) = ccwLoop 1 t₁ ∧
      Complex.exp (α * Complex.I) * ((Complex.I - a) / (1 - (starRingEnd ℂ) a * Complex.I)) =
        ccwLoop 1 t₂ ∧
      Complex.exp (α * Complex.I) * ((-1 - a) / (1 - (starRingEnd ℂ) a * (-1))) =
        ccwLoop 1 t₃ :=
  exists_mobius_eq_three_points_aux t₁ t₂ t₃ h₁₂ h₂₃ h₃₁

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Three-point normalization by automorphisms of the unit disk. For real numbers `t₁ < t₂ < t₃ < t₁ + 1`
there is a disk automorphism `φ(z) = e^{iα} (z - a) / (1 - ā z)`, `|a| < 1`, `α` real, with
`φ(1) = e^{2πit₁}`, `φ(i) = e^{2πit₂}` and `φ(-1) = e^{2πit₃}`. -/
theorem exists_mobius_eq_three_points (t₁ t₂ t₃ : ℝ) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃)
    (h₃₁ : t₃ < t₁ + 1) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧
      Complex.exp (α * Complex.I) * ((1 - a) / (1 - (starRingEnd ℂ) a * 1)) = ccwLoop 1 t₁ ∧
      Complex.exp (α * Complex.I) * ((Complex.I - a) / (1 - (starRingEnd ℂ) a * Complex.I)) =
        ccwLoop 1 t₂ ∧
      Complex.exp (α * Complex.I) * ((-1 - a) / (1 - (starRingEnd ℂ) a * (-1))) =
        ccwLoop 1 t₃ := by
  first
  | exact _root_.solution t₁ t₂ t₃ h₁₂ h₂₃ h₃₁
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
