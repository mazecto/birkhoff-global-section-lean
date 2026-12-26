import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_FiniteEnergyPlane_exists_compactSupport_field_eq_reeb_near
import Theorems.Thm_FiniteEnergyPlane_liouville_flow_fderiv_eq
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem exists_reebFlow_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  obtain ⟨X, hX, hsupp, hdH, hnear⟩ := exists_compactSupport_field_eq_reeb_near H hH
  obtain ⟨Φ, hΦ, h0, hgrp, hflow, hinj, hpush⟩ :=
    FlowCalculus.exists_smooth_flow_of_compact_support X hX hsupp
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hHΦ : ∀ t x, H (Φ t x) = H x := by
    intro t x
    have hd : ∀ s, HasDerivAt (fun s => H (Φ s x)) 0 s := by
      intro s
      have := HasFDerivAt.comp_hasDerivAt (x := s) (hHd (Φ s x)).hasFDerivAt (hflow s x)
      rw [hdH] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    simpa [h0] using this
  have hS : ∀ t, ∀ x ∈ energySurface H, Φ t x ∈ energySurface H := fun t x hx => by
    simp only [energySurface, Set.mem_setOf_eq] at hx ⊢
    rw [hHΦ, hx]
  have hXS : ∀ y ∈ energySurface H, X y = reeb H y := fun y hy => (hnear y hy).self_of_nhds.1
  refine ⟨Φ, hΦ, h0, hgrp, hinj, hHΦ, fun t x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [← hXS _ (hS t x hx)]; exact hflow t x
  · rw [← hXS _ hx, ← hXS _ (hS t x hx)]; exact hpush t x
  · intro v hv
    exact liouville_flow_fderiv_eq H hHd X hX Φ hΦ h0 hflow hHΦ
      (fun y hy => (hnear y hy).mono fun z hz => hz.2)
      (fun y hy w hw => by rw [hXS y hy]; exact (reeb_spec H hH y hy).2.2.2 w hw) t x hx v hv

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v :=
  exists_reebFlow_aux H hH

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A global smooth flow extending the Reeb flow of a strictly star-shaped level `S = H⁻¹(1)`:
there is a jointly smooth one-parameter group `Φ` of maps of `V n` with injective differentials
which preserves `H`, and which at every point `x ∈ S` moves along the Reeb field, maps `R(x)` to
`R(Φₜ x)` under its differential, and preserves `λ₀` on `ker dH(x)`. -/
theorem exists_reebFlow {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  first
  | exact _root_.solution H hH
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
