import Mathlib
import Definitions.Def_HryniewiczCriterion_Basic
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Module

section




section
 open scoped ContDiff
namespace HryniewiczCriterion
variable {H : R4 → ℝ}
private lemma ne_zero_of_dH_pos {y : R4} (hy : 0 < fderiv ℝ H y y) : y ≠ 0 := by
  rintro rfl; simp at hy

end HryniewiczCriterion
end

section
 open Set Filter Topology
 open scoped ContDiff
noncomputable section
namespace HryniewiczCriterion
variable {H : R4 → ℝ}
/-- Smooth radial projection onto a strictly star-shaped level. -/
private theorem exists_contDiffAt_radial_projection_aux (hS : IsStrictlyStarShapedLevel H) :
    ∃ r : R4 → ℝ, (∀ y, y ≠ 0 → 0 < r y ∧ H (r y • y) = 1 ∧ ContDiffAt ℝ ∞ r y) ∧
      ∀ y, H y = 1 → r y = 1 := by
  have hex : ∀ y : R4, ∃ r : ℝ, y ≠ 0 → 0 < r ∧ H (r • y) = 1 := fun y => by
    by_cases hy : y = 0
    · exact ⟨1, fun h => absurd hy h⟩
    · obtain ⟨r, hr, -⟩ := hS.2.1 y hy
      exact ⟨r, fun _ => hr⟩
  choose r hr using hex
  have huniq : ∀ y : R4, y ≠ 0 → ∀ s : ℝ, 0 < s → H (s • y) = 1 → s = r y := fun y hy s hs h => by
    obtain ⟨q, -, hq⟩ := hS.2.1 y hy
    rw [hq s ⟨hs, h⟩, hq (r y) (hr y hy)]
  refine ⟨r, fun y hy => ⟨(hr y hy).1, (hr y hy).2, ?_⟩, fun y hy => ?_⟩
  · set Ψ : R4 × ℝ → R4 × ℝ := fun q => (q.1, H (q.2 • q.1))
    have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (hS.1.comp (contDiff_snd.smul contDiff_fst))
    set r₀ := r y
    have hr0 : 0 < r₀ := (hr y hy).1
    have hH : H (r₀ • y) = 1 := (hr y hy).2
    have hD : 0 < fderiv ℝ H (r₀ • y) y := by
      have := hS.2.2 _ hH
      rw [map_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_left hr0).1 this
    set q₀ : R4 × ℝ := (y, r₀)
    have hd : HasFDerivAt Ψ (fderiv ℝ Ψ q₀) q₀ := ((hΨ.differentiable (by simp)) q₀).hasFDerivAt
    have hinj : Function.Injective (fderiv ℝ Ψ q₀) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.1 = 0 := by
        have h2 : HasFDerivAt (fun q : R4 × ℝ => (Ψ q).1) (ContinuousLinearMap.fst ℝ R4 ℝ) q₀ :=
          hasFDerivAt_fst
        have h3 := congrArg (fun T : (R4 × ℝ) →L[ℝ] R4 => T v) (hd.fst.unique h2)
        simp only [ContinuousLinearMap.comp_apply, hv] at h3
        simpa using h3.symm
      have h2 : fderiv ℝ Ψ q₀ v = v.2 • (0, fderiv ℝ H (r₀ • y) y) := by
        have hv' : v = v.2 • ((0, 1) : R4 × ℝ) := Prod.ext (by simp [h1]) (by simp)
        have hl : HasDerivAt (fun t : ℝ => ((y, t) : R4 × ℝ)) (0, 1) r₀ :=
          (hasDerivAt_const r₀ y).prodMk (hasDerivAt_id r₀)
        have a1 := hd.comp_hasDerivAt r₀ hl
        have hm : HasDerivAt (fun t : ℝ => t • y) y r₀ := by
          simpa using (hasDerivAt_id r₀).smul_const y
        have a2 : HasDerivAt (fun t : ℝ => ((y, H (t • y)) : R4 × ℝ)) (0, fderiv ℝ H (r₀ • y) y) r₀ :=
          (hasDerivAt_const r₀ y).prodMk
            (((hS.1.differentiable (by simp)) (r₀ • y)).hasFDerivAt.comp_hasDerivAt r₀ hm)
        rw [hv', map_smul]
        simp only [Prod.smul_snd, smul_eq_mul, mul_one]
        congr 1
        exact a1.unique a2
      rw [hv] at h2
      have h3 := congrArg Prod.snd h2
      simp only [Prod.snd_zero, Prod.smul_snd, smul_eq_mul] at h3
      exact Prod.ext h1 ((mul_eq_zero.1 h3.symm).resolve_right hD.ne')
    let e : (R4 × ℝ) ≃L[ℝ] (R4 × ℝ) :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ q₀ : (R4 × ℝ) →ₗ[ℝ] (R4 × ℝ))
        hinj).toContinuousLinearEquiv
    have he : ((e : (R4 × ℝ) →L[ℝ] (R4 × ℝ))) = fderiv ℝ Ψ q₀ := by ext v <;> rfl
    have hd' : HasFDerivAt Ψ (e : (R4 × ℝ) →L[ℝ] (R4 × ℝ)) q₀ := by rw [he]; exact hd
    have hc : ContDiffAt ℝ ∞ Ψ q₀ := hΨ.contDiffAt
    set g := hc.localInverse hd' (by simp)
    have hq0 : Ψ q₀ = (y, 1) := by simp only [Ψ, q₀, hH]
    have hg0 : g (y, 1) = q₀ := by rw [← hq0]; exact hc.localInverse_apply_image hd' (by simp)
    have hgc : ContDiffAt ℝ ∞ g (y, 1) := by rw [← hq0]; exact hc.to_localInverse hd' (by simp)
    have hinv : ∀ᶠ x in 𝓝 ((y, 1) : R4 × ℝ), Ψ (g x) = x := by
      rw [← hq0]; exact (hc.hasStrictFDerivAt' hd' (by simp)).eventually_right_inverse
    have hin : ContDiffAt ℝ ∞ (fun x : R4 => ((x, 1) : R4 × ℝ)) y :=
      contDiffAt_id.prodMk contDiffAt_const
    refine (contDiff_snd.contDiffAt.comp y (ContDiffAt.comp y hgc hin)).congr_of_eventuallyEq ?_
    have hpos : ∀ᶠ x in 𝓝 y, 0 < (g (x, 1)).2 := by
      have hcg : ContinuousAt (fun x : R4 => (g (x, 1)).2) y :=
        continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun x : R4 => ((x, 1) : R4 × ℝ)) hgc.continuousAt hin.continuousAt)
      refine hcg.eventually (lt_mem_nhds ?_)
      show 0 < (g (y, 1)).2
      rw [hg0]; exact hr0
    filter_upwards [hin.continuousAt.eventually hinv, hpos, isOpen_ne.mem_nhds hy] with x h1 h2 h3
    have e1 : (g (x, 1)).1 = x := congrArg Prod.fst h1
    have e2 : H ((g (x, 1)).2 • (g (x, 1)).1) = 1 := congrArg Prod.snd h1
    rw [e1] at e2
    exact (huniq x h3 _ h2 e2).symm
  · have hy0 : y ≠ 0 := ne_zero_of_dH_pos (hS.2.2 y hy)
    exact (huniq y hy0 1 one_pos (by rw [one_smul]; exact hy)).symm

end HryniewiczCriterion
end

open HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

private theorem solution {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) :
    ∃ r : R4 → ℝ, (∀ y, y ≠ 0 → 0 < r y ∧ H (r y • y) = 1 ∧ ContDiffAt ℝ ∞ r y) ∧
      ∀ y, H y = 1 → r y = 1 :=
  HryniewiczCriterion.exists_contDiffAt_radial_projection_aux hS

end
end

namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

/-- Smooth radial projection to a star-shaped level. -/
theorem exists_contDiffAt_radial_projection {H : R4 → ℝ} (hS : IsStrictlyStarShapedLevel H) :
    ∃ r : R4 → ℝ, (∀ y, y ≠ 0 → 0 < r y ∧ H (r y • y) = 1 ∧ ContDiffAt ℝ ∞ r y) ∧
      ∀ y, H y = 1 → r y = 1 := by
  first
  | exact _root_.solution hS
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
