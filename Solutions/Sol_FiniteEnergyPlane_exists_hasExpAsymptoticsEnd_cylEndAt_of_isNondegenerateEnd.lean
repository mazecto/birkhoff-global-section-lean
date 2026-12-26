import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_asymptotic_eigenvector
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_comp_affine
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_comp_affine
import Theorems.Thm_FiniteEnergyPlane_expDecayCInfty_comp_shift



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff Real

lemma kcEnd_cylEnd (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (s t : ℝ) :
    z₀ + (r : ℂ) * cylEnd s t = cylEndAt z₀ (s + -Real.log r / (2 * π)) t := by
  unfold cylEnd cylEndAt cwLoop
  have hexp : Real.exp (-(2 * π * (s + -Real.log r / (2 * π)))) = r * Real.exp (-(2 * π * s)) := by
    have hπ : (2 * π) ≠ 0 := by positivity
    rw [show -(2 * π * (s + -Real.log r / (2 * π))) = Real.log r + -(2 * π * s) by
      field_simp; ring, Real.exp_add, Real.exp_log hr]
  rw [hexp]
  push_cast
  ring

lemma kcEnd_expDecay_zero (b : ℝ) : ExpDecayCInfty (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) b := by
  refine ⟨⟨0, contDiffOn_const⟩, fun m => ⟨0, 0, fun s _ t => ?_⟩⟩
  have : iteratedFDeriv ℝ m (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) (s, t) = 0 := by
    simp [iteratedFDeriv_zero_fun]
  rw [this, norm_zero, zero_mul]

lemma kcEnd_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ × ℝ → F) (b : ℝ)
    (hg : ExpDecayCInfty g b) (σ : ℝ) :
    ExpDecayCInfty (fun p : ℝ × ℝ => g (p.1 - σ, p.2)) b := by
  have h := expDecayCInfty_comp_shift g b hg (fun _ => 0) 1 one_pos (kcEnd_expDecay_zero 1)
    (-σ, 0)
  have he : (fun p : ℝ × ℝ => g (p.1 - σ, p.2)) =
      fun p => g (p + (-σ, 0) + (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) p) := by
    funext p; congr 1; ext <;> simp [sub_eq_add_neg]
  rw [he]; exact h

/-- Local exponential `C^∞` asymptotics at a nondegenerate puncture `z` of a finite-energy curve on
`B(z, r) \ {z}`, in the cylindrical coordinates `cylEndAt z`. -/
theorem exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b := by
  have hu' := (isFiniteEnergyCurve_comp_affine H J z r hr u hu).1
  have hnd' := isNondegenerateEnd_comp_affine H u z r hr Q ε hnd
  obtain ⟨b, hb, d, c, hA, hW⟩ := (asymptotic_eigenvector H hH J hJ _ hu' Q ε hε hnd').1
  set σ : ℝ := -Real.log r / (2 * π) with hσ
  have hpt : ∀ p : ℝ × ℝ, u (cylEndAt z p.1 p.2) =
      (fun y => u (z + (r : ℂ) * y)) (cylEnd (p.1 - σ) p.2) := fun p => by
    show _ = u (z + (r : ℂ) * cylEnd (p.1 - σ) p.2)
    rw [kcEnd_cylEnd z r hr, ← hσ, sub_add_cancel]
  refine ⟨b, hb, d - ε * Q.T * σ, c, ?_, ?_⟩
  · convert kcEnd_shift _ b hA σ using 2 with p
    simp only [endA, hpt p]
    ring
  · convert kcEnd_shift _ b hW σ using 2 with p
    simp only [endW, hpt p]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u (cylEndAt z) Q ε b :=
  exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd_aux H hH J hJ u z r hr hu Q ε hε hnd
