import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Theorems.Thm_HryniewiczCriterion_czIndexOfPath_ge_three_iff
import Theorems.Thm_HryniewiczCriterion_windingInterval_narrow
import Theorems.Thm_HryniewiczCriterion_exists_isAngleLift_near

section


open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

private theorem exists_pos_forall_three_le_czIndexOfPath_aux (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContDiffOn ℝ ∞ (fun t i j => φ t i j) (Icc 0 1))
    (hsymp : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det = 1) (h0 : φ 0 = 1) (h3 : 3 ≤ czIndexOfPath φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ ∞ (fun t i j => ψ t i j) (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (ψ t).det = 1) → ψ 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) → 3 ≤ czIndexOfPath ψ := by
  obtain ⟨a, b, hab, hW, hw⟩ := windingInterval_narrow φ hφ hsymp h0
  have h1 : ∀ d ∈ windingInterval φ, 1 < d :=
    (czIndexOfPath_ge_three_iff φ a b hab hW (by linarith)).1 h3
  have ha : 1 < a := h1 a (by rw [hW]; exact ⟨le_rfl, hab⟩)
  have hpi := Real.pi_pos
  obtain ⟨ε, hε, H⟩ := exists_isAngleLift_near φ hφ.continuousOn
    (fun t ht => by rw [hsymp t ht]; exact one_ne_zero) (2 * Real.pi * (a - 1))
    (by have : 0 < a - 1 := by linarith
        positivity)
  refine ⟨ε, hε, fun ψ hψ hs hψ0 hc => ?_⟩
  obtain ⟨a', b', hab', hW', hw'⟩ := windingInterval_narrow ψ hψ hs hψ0
  refine (czIndexOfPath_ge_three_iff ψ a' b' hab' hW' (by linarith)).2 ?_
  rintro d ⟨s, hs, η, hη, rfl⟩
  obtain ⟨θ, hθ, hθη⟩ := H ψ hψ.continuousOn (hψ0.trans h0.symm) hc s η hη
  have h2 : (θ 1 - s) / (2 * Real.pi) ∈ windingInterval φ := ⟨s, hs, θ, hθ, rfl⟩
  rw [hW] at h2
  have h4 := h2.1
  rw [le_div_iff₀ (by positivity)] at h4
  have h5 := (abs_lt.1 (hθη 1 ⟨zero_le_one, le_rfl⟩)).2
  rw [lt_div_iff₀ (by positivity)]
  linarith

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContDiffOn ℝ ∞ (fun t i j => φ t i j) (Icc 0 1))
    (hsymp : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det = 1) (h0 : φ 0 = 1) (h3 : 3 ≤ czIndexOfPath φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ ∞ (fun t i j => ψ t i j) (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (ψ t).det = 1) → ψ 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) → 3 ≤ czIndexOfPath ψ :=
  exists_pos_forall_three_le_czIndexOfPath_aux φ hφ hsymp h0 h3

end

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- The condition `μ_CZ ≥ 3` is open in the `C⁰` topology on smooth paths in `Sp(1)` starting at the identity,
degenerate paths included. -/
theorem exists_pos_forall_three_le_czIndexOfPath (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContDiffOn ℝ ∞ (fun t i j => φ t i j) (Icc 0 1))
    (hsymp : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det = 1) (h0 : φ 0 = 1) (h3 : 3 ≤ czIndexOfPath φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ ∞ (fun t i j => ψ t i j) (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (ψ t).det = 1) → ψ 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) → 3 ≤ czIndexOfPath ψ := by
  first
  | exact _root_.solution φ hφ hsymp h0 h3
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
