import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Geometry.Manifold.PartitionOfUnity

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem nsc_two_le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 le_top

/-- `(∂ₜh, -∂ₛh)` -/
private noncomputable def nscY (h : ℂ → ℝ) (z : ℂ) : ℂ := ⟨dt h z, -ds h z⟩

/-- the divergence -/
private noncomputable def nscDiv (X : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im

private theorem nscY_eq (h : ℂ → ℝ) :
    nscY h = fun z => dt h z • (1 : ℂ) + (-ds h z) • Complex.I := by
  funext z; apply Complex.ext <;> simp [nscY]

private theorem nscY_contDiff {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (nscY h) := by
  have h1 : ∀ w : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ h z w := fun w =>
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [nscY_eq]
  exact ((h1 _).smul contDiff_const).add ((h1 _).neg.smul contDiff_const)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff

private theorem nsc_partial {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : P × ℂ → E} (hf : ContDiff ℝ ∞ f) (p : P) (z : ℂ) :
    fderiv ℝ (fun w => f (p, w)) z = (fderiv ℝ f (p, z)).comp (ContinuousLinearMap.inr ℝ P ℂ) :=
  ((hf.differentiable (by simp) (p, z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p z)).fderiv

private theorem nsc_Y_continuous {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {h : P → ℂ → ℝ}
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) :
    Continuous fun q : P × ℂ => nscY (h q.1) q.2 := by
  have h1 : ∀ w : ℂ, Continuous fun q : P × ℂ => fderiv ℝ (h q.1) q.2 w := by
    intro w
    have e : (fun q : P × ℂ => fderiv ℝ (h q.1) q.2 w) =
        fun q => fderiv ℝ (fun q : P × ℂ => h q.1 q.2) q (0, w) := by
      funext q
      have := nsc_partial hh q.1 q.2
      simp only at this
      rw [show fderiv ℝ (h q.1) q.2 = _ from this]
      simp
    rw [e]
    exact (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have e : (fun q : P × ℂ => nscY (h q.1) q.2) = fun q =>
      fderiv ℝ (h q.1) q.2 Complex.I • (1 : ℂ) + (-fderiv ℝ (h q.1) q.2 1) • Complex.I := by
    funext q; rw [nscY_eq]; rfl
  rw [e]
  exact ((h1 _).smul continuous_const).add ((h1 _).neg.smul continuous_const)

private theorem exists_small_exact_change_zeros_nondegenerate_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (U : Set ℂ) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0) :
    ∃ (h : ℂ → ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ (fun q : ℂ × ℂ => h q.1 q.2) ∧ (∀ z, h 0 z = 0) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ c, tsupport (h c) ⊆ K) ∧
      ∀ δ > 0, ∃ c, ‖c‖ < δ ∧ ∀ z ∈ U, X z + nscY (h c) z = 0 →
        LinearMap.det (fderiv ℝ (fun z => X z + nscY (h c) z) z : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
  have hUc : IsCompact (closure U) := hUb.isCompact_closure
  have hXD : Differentiable ℝ X := hX.differentiable (by simp)
  have hZ : IsCompact (closure U ∩ {z | X z = 0}) :=
    hUc.inter_right (isClosed_eq hX.continuous continuous_const)
  have hZU : closure U ∩ {z | X z = 0} ⊆ U := by
    intro z hz
    by_contra h
    exact hfr z ⟨hz.1, fun h' => h (interior_subset h')⟩ hz.2
  obtain ⟨K₁, hK₁, hZK, hK₁U⟩ := exists_compact_between hZ hU hZU
  obtain ⟨K₂, hK₂, hK₁₂, hK₂U⟩ := exists_compact_between hK₁ hU hK₁U
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ ℂ)
    (isOpen_interior (s := K₂)) hK₁.isClosed hK₁₂
  replace hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 hχ
  set h : ℂ → ℂ → ℝ := fun c z => χ z * (c.re * z.im - c.im * z.re) with hhd
  have hh : ContDiff ℝ ∞ fun q : ℂ × ℂ => h q.1 q.2 := by
    have r : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have i : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    exact (hχ.comp contDiff_snd).mul (((r.comp contDiff_fst).mul (i.comp contDiff_snd)).sub
      ((i.comp contDiff_fst).mul (r.comp contDiff_snd)))
  have hh0 : ∀ z, h 0 z = 0 := fun z => by simp [hhd]
  refine ⟨h, K₂, hh, hh0, hK₂, hK₂U, fun c => ?_, fun δ hδ => ?_⟩
  · refine closure_minimal (fun z hz => ?_) hK₂.isClosed
    have h1 : z ∈ Function.support χ := fun h' => hz (by simp [hhd, h'])
    rw [hχs] at h1
    exact interior_subset h1
  have hin : ∀ c, ∀ z ∈ interior K₁, nscY (h c) z = c := by
    intro c z hz
    have h1 : h c =ᶠ[𝓝 z] fun z => c.re * z.im - c.im * z.re := by
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      simp only [hhd, (hχ1 y).1 (interior_subset hy), one_mul]
    have h2 : HasFDerivAt (fun z : ℂ => c.re * z.im - c.im * z.re)
        (c.re • Complex.imCLM - c.im • Complex.reCLM) z :=
      (Complex.imCLM.hasFDerivAt.const_mul c.re).sub (Complex.reCLM.hasFDerivAt.const_mul c.im)
    have h3 := h1.fderiv_eq (𝕜 := ℝ)
    rw [h2.fderiv] at h3
    apply Complex.ext <;> simp [nscY, dt, ds, h3]
  have hfar : ∀ᶠ c in 𝓝 (0 : ℂ), ∀ z ∈ closure U \ interior K₁, X z + nscY (h c) z ≠ 0 := by
    refine (hUc.diff isOpen_interior).eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun q : ℂ × ℂ => X q.2 + nscY (h q.1) q.2 :=
      (hX.continuous.comp continuous_snd).add (nsc_Y_continuous hh)
    refine hc.continuousAt.eventually_ne ?_
    have h1 : nscY (h 0) z = 0 := by
      have : h 0 = fun _ => 0 := funext hh0
      rw [this]; apply Complex.ext <;> simp [nscY, dt, ds]
    simp only [h1, add_zero]
    exact fun h' => hz.2 (hZK ⟨hz.1, h'⟩)
  obtain ⟨δ', hδ', hfar'⟩ := Metric.eventually_nhds_iff.1 hfar
  -- Sard
  have hS : volume ((fun z => -X z) '' {z | LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun z => -fderiv ℝ X z) (fun z _ => (hXD z).hasFDerivAt.neg.hasFDerivWithinAt) fun z hz => ?_
    have h1 : LinearMap.det (-(fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) = 0 := by
      rw [← neg_one_smul ℝ, LinearMap.det_smul, show LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) = 0 from hz, mul_zero]
    exact h1
  have hdense := Measure.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 hS)
  obtain ⟨c, hc, hcs⟩ := hdense.exists_mem_open isOpen_ball (nonempty_ball.2 (lt_min hδ hδ') :
    (ball (0 : ℂ) (min δ δ')).Nonempty)
  rw [mem_ball_zero_iff, lt_min_iff] at hcs
  refine ⟨c, hcs.1, fun z hz h0 hdet => ?_⟩
  have hzK : z ∈ interior K₁ := by
    by_contra h'
    exact hfar' (by simpa using hcs.2) z ⟨subset_closure hz, h'⟩ h0
  refine hc ⟨z, ?_, ?_⟩
  · have h1 : (fun z => X z + nscY (h c) z) =ᶠ[𝓝 z] fun z => X z + c := by
      filter_upwards [isOpen_interior.mem_nhds hzK] with y hy
      rw [hin c y hy]
    rw [h1.fderiv_eq, fderiv_add_const] at hdet
    exact hdet
  · rw [hin c z hzK] at h0
    exact (eq_neg_of_add_eq_zero_right h0).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (U : Set ℂ) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0) :
    ∃ (h : ℂ → ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ (fun q : ℂ × ℂ => h q.1 q.2) ∧ (∀ z, h 0 z = 0) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ c, tsupport (h c) ⊆ K) ∧
      ∀ δ > 0, ∃ c, ‖c‖ < δ ∧ ∀ z ∈ U, X z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ) = 0 →
        LinearMap.det (fderiv ℝ (fun z => X z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ)) z : ℂ →ₗ[ℝ] ℂ) ≠ 0 :=
  exists_small_exact_change_zeros_nondegenerate_aux X hX U hU hUb hfr

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Making the zeros of a planar field nondegenerate by a divergence-free change. Let `X` be a smooth vector field on `ℂ` and `U` a bounded
open set without zeros of `X` on its frontier. There are a smooth family of functions `h c : ℂ → ℝ`, `c ∈ ℂ`, with `h 0 = 0`, all supported in
one compact subset `K` of `U`, such that for arbitrarily small `c` every zero in `U` of `X + (∂ₜ(h c), -∂ₛ(h c))` is nondegenerate. -/
theorem exists_small_exact_change_zeros_nondegenerate (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (U : Set ℂ) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0) :
    ∃ (h : ℂ → ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ (fun q : ℂ × ℂ => h q.1 q.2) ∧ (∀ z, h 0 z = 0) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ c, tsupport (h c) ⊆ K) ∧
      ∀ δ > 0, ∃ c, ‖c‖ < δ ∧ ∀ z ∈ U, X z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ) = 0 →
        LinearMap.det (fderiv ℝ (fun z => X z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ)) z : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
  first
  | exact _root_.solution X hX U hU hUb hfr
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
