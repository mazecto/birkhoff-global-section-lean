import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Theorems.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_graphChart_crCoeff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

section




/-! # The structure of a graph chart in product coordinates -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace SOP

/-- `DΦ⁻¹ ∘ Jt(Φ) ∘ DΦ` at `q`. -/
private def cj (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (q : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (fderiv ℝ Φ q).inverse.comp ((Jt (Φ q)).comp (fderiv ℝ Φ q))

private lemma isInvertible_of_bijective {D : (ℂ × ℂ) →L[ℝ] V 1} (h : Function.Bijective D) :
    D.IsInvertible :=
  ⟨(LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv, rfl⟩

private lemma inverse_apply {D : (ℂ × ℂ) →L[ℝ] V 1} (h : Function.Bijective D) (x : ℂ × ℂ) :
    D.inverse (D x) = x := by
  obtain ⟨e, rfl⟩ := isInvertible_of_bijective h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

private lemma apply_inverse {D : (ℂ × ℂ) →L[ℝ] V 1} (h : Function.Bijective D) (x : V 1) :
    D (D.inverse x) = x := by
  obtain ⟨e, rfl⟩ := isInvertible_of_bijective h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply x

/-- `(A, y) ↦ A⁻¹ ∘ Jt y ∘ A` is smooth at invertible `A`. -/
private lemma contDiffAt_conj (Jt : V 1 → V 1 →L[ℝ] V 1) {A : (ℂ × ℂ) →L[ℝ] V 1} {y : V 1}
    (hA : A.IsInvertible) (hJ : ContDiffAt ℝ ∞ Jt y) :
    ContDiffAt ℝ ∞ (fun p : ((ℂ × ℂ) →L[ℝ] V 1) × V 1 =>
      p.1.inverse.comp ((Jt p.2).comp p.1)) (A, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ((ℂ × ℂ) →L[ℝ] V 1) × V 1 => p.1.inverse) (A, y) :=
    ContDiffAt.comp (A, y) (g := ContinuousLinearMap.inverse) (f := Prod.fst)
      hA.contDiffAt_map_inverse contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : ((ℂ × ℂ) →L[ℝ] V 1) × V 1 => Jt p.2) (A, y) :=
    ContDiffAt.comp (A, y) (g := Jt) (f := Prod.snd) hJ contDiffAt_snd
  exact h1.clm_comp (h2.clm_comp contDiffAt_fst)

private lemma contDiffAt_cj (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (q : ℂ × ℂ)
    (hΦ : ContDiffAt ℝ ∞ Φ q) (hb : Function.Bijective (fderiv ℝ Φ q))
    (hJ : ContDiffAt ℝ ∞ Jt (Φ q)) : ContDiffAt ℝ ∞ (cj Φ Jt) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q => (fderiv ℝ Φ q, Φ q)) q :=
    (hΦ.fderiv_right (m := ∞) (by simp)).prodMk hΦ
  exact ContDiffAt.comp q (contDiffAt_conj Jt (isInvertible_of_bijective hb) hJ) h1

private lemma graphDbarPoint_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (P : ℂ [×1]→L[ℝ] ℂ) : graphDbarPoint Φ Jt (z, b, P) =
      (cj Φ Jt (z, b) (1, P ![1])).2 - P ![(cj Φ Jt (z, b) (1, P ![1])).1] := by
  simp only [graphDbarPoint, cj, ContinuousLinearMap.comp_apply, continuousMultilinearCurryFin1_apply]
  have h : ∀ a : ℂ, (Fin.snoc 0 a : Fin 1 → ℂ) = ![a] := fun a => by
    ext i; fin_cases i; rfl
  simp only [h]

/-- The zero section is holomorphic: `cj (1, 0) = (i, 0)`. -/
private lemma cj_one (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (u₀ : ℂ → V 1) (z : ℂ)
    (hd : DifferentiableAt ℝ Φ (z, 0)) (hb : Function.Bijective (fderiv ℝ Φ (z, 0)))
    (hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 z] u₀)
    (hJ : (Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1))
    (hu : JHolomorphic.dbarJ Jt u₀ z = 0) : cj Φ Jt (z, 0) (1, 0) = (Complex.I, 0) := by
  have hc : HasFDerivAt (fun z' => Φ (z', 0))
      ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
    HasFDerivAt.comp z hd.hasFDerivAt (hasFDerivAt_prodMk_left z 0)
  have hu' := hc.congr_of_eventuallyEq hev.symm
  have hdu : ∀ a : ℂ, fderiv ℝ u₀ z a = fderiv ℝ Φ (z, 0) (a, 0) := fun a => by
    rw [hu'.fderiv]; rfl
  rw [JHolomorphic.dbarJ, hdu, hdu] at hu
  have hJI : Jt (u₀ z) (fderiv ℝ Φ (z, 0) (1, 0)) = fderiv ℝ Φ (z, 0) (Complex.I, 0) := by
    have h1 := eq_neg_of_add_eq_zero_left hu
    have h2 := congrArg (fun T : V 1 →L[ℝ] V 1 => T (fderiv ℝ Φ (z, 0) (Complex.I, 0))) hJ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at h2
    rw [h1, map_neg, h2, neg_neg]
  have h0 : Φ (z, 0) = u₀ z := hev.self_of_nhds
  simp only [cj, ContinuousLinearMap.comp_apply]
  rw [h0, hJI, inverse_apply hb]

private lemma cj_sq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (q : ℂ × ℂ)
    (hb : Function.Bijective (fderiv ℝ Φ q))
    (hJ : (Jt (Φ q)).comp (Jt (Φ q)) = -ContinuousLinearMap.id ℝ (V 1)) (x : ℂ × ℂ) :
    cj Φ Jt q (cj Φ Jt q x) = -x := by
  have h2 := congrArg (fun T : V 1 →L[ℝ] V 1 => T (fderiv ℝ Φ q x)) hJ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply] at h2
  simp only [cj, ContinuousLinearMap.comp_apply]
  rw [apply_inverse hb, h2, map_neg, inverse_apply hb]

/-- Derivative of the defect along a line through the zero section. -/
private lemma hasDerivAt_line (M : ℂ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) (hM : DifferentiableAt ℝ M 0)
    (h0 : M 0 (1, 0) = (Complex.I, 0)) (b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) :
    HasDerivAt (fun t : ℝ => (M (t • b) (1, (t • P) ![1])).2 -
        (t • P) ![(M (t • b) (1, (t • P) ![1])).1])
      ((M 0 (0, P ![1])).2 - P ![Complex.I] + fderiv ℝ (fun b' => (M b' (1, 0)).2) 0 b) 0 := by
  let Q : ℂ →L[ℝ] ℂ := continuousMultilinearCurryFin1 ℝ ℂ ℂ P
  have hQ : ∀ a, P ![a] = Q a := fun a => by
    simp only [Q, continuousMultilinearCurryFin1_apply]
    congr 1; ext i; fin_cases i; rfl
  simp only [ContinuousMultilinearMap.smul_apply, hQ]
  have hl : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [id, one_smul] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) b
  have hm : HasDerivAt (fun t : ℝ => M (t • b)) (fderiv ℝ M 0 b) 0 := by
    have h : HasFDerivAt M (fderiv ℝ M 0) ((0 : ℝ) • b) := by
      rw [zero_smul]; exact hM.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h hl
  have hv : HasDerivAt (fun t : ℝ => ((1 : ℂ), t • Q 1)) ((0 : ℂ), Q 1) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const _ _) ?_
    simpa only [id, one_smul] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (Q 1)
  have hy := HasDerivAt.clm_apply hm hv
  simp only [zero_smul] at hy
  have hy2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt hy
  have hy1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (Q.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt hy
  have hy3 := HasDerivAt.smul (hasDerivAt_id (0 : ℝ)) hy1
  have hB : fderiv ℝ (fun b' => (M b' (1, 0)).2) 0 b = (fderiv ℝ M 0 b (1, 0)).2 := by
    have h := (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.apply ℝ (ℂ × ℂ)
      ((1, 0) : ℂ × ℂ))).hasFDerivAt (x := M 0)).comp (0 : ℂ) hM.hasFDerivAt
    have h' : HasFDerivAt (fun b' => (M b' (1, 0)).2) _ 0 := h
    rw [h'.fderiv]; rfl
  have hfin : HasDerivAt (fun t : ℝ => (M (t • b) (1, t • Q 1)).2 -
      t • Q (M (t • b) (1, t • Q 1)).1) _ 0 := HasDerivAt.sub hy2 hy3
  rw [hB]
  convert hfin using 1
  simp [h0]
  ring

/-- The zeroth-order coefficient. -/
private def Bcl (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse (Jt (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0

private lemma contDiffAt_Bcl (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ)
    (h : ContDiffAt ℝ ∞ (cj Φ Jt) (z, 0)) : ContDiffAt ℝ ∞ (Bcl Φ Jt) z := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun z b : ℂ => (cj Φ Jt (z, b) (1, 0)).2) (z, 0) :=
    contDiffAt_snd.comp _ (h.clm_apply contDiffAt_const)
  exact ContDiffAt.fderiv (m := ∞) (n := ∞) (f := fun z b : ℂ => (cj Φ Jt (z, b) (1, 0)).2)
    (g := fun _ => (0 : ℂ)) h1 contDiffAt_const (by simp)

end SOP

end

end FiniteEnergyPlane

/-! # Coefficients of the linearized operator -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace SOP

private lemma isPreconnected_ball_diff {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected (ball (0 : ℂ) 1 \ s) := by
  set g : ℂ → ℂ := fun z => ((Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) z : ℂ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hgi : Function.Injective g := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have hpre : (g ⁻¹' s).Countable := hs.preimage hgi
  have hconn := hpre.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have himg : g '' (g ⁻¹' s)ᶜ = ball (0 : ℂ) 1 \ s := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Homeomorph.unitBall x).2, hx⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨Homeomorph.unitBall.symm ⟨z, hz⟩, ?_, ?_⟩
      · show g _ ∉ s
        simpa [hg] using hzs
      · simp [hg]
  rw [← himg]
  exact hconn.isPreconnected.image _ hgc.continuousOn

/-- The complex structure on `ℂ = ℝ²` with `1 ↦ e`. -/
private def cs (e : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight e + Complex.imCLM.smulRight ((-(e.im)⁻¹ : ℝ) • (1 + e.re • e))

private lemma cs_one (e : ℂ) : cs e 1 = e := by simp [cs]

private lemma cs_apply (e x : ℂ) : cs e x = x.re • e + x.im • ((-(e.im)⁻¹ : ℝ) • (1 + e.re • e)) := rfl

private lemma cs_sq (e : ℂ) (he : e.im ≠ 0) : (cs e).comp (cs e) = -ContinuousLinearMap.id ℝ ℂ := by
  ext x
  rw [ContinuousLinearMap.comp_apply, cs_apply e (cs e x), cs_apply e x]
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, Complex.neg_re, Complex.neg_im]
    field_simp
    ring

private lemma im_ne_zero_of_sq (T : ℂ →L[ℝ] ℂ) (h : ∀ x, T (T x) = -x) : (T 1).im ≠ 0 := by
  intro h0
  have h1 : T 1 = (T 1).re • (1 : ℂ) := by
    apply Complex.ext <;> simp [h0]
  have h2 := h 1
  rw [h1, map_smul, h1] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  nlinarith [mul_self_nonneg (T 1).re]

private lemma eq_cs_of_sq (T : ℂ →L[ℝ] ℂ) (h : ∀ x, T (T x) = -x) : T = cs (T 1) := by
  have hne := im_ne_zero_of_sq T h
  have hx : ∀ x : ℂ, x = x.re • (1 : ℂ) + x.im • Complex.I := fun x => by
    apply Complex.ext <;> simp
  have h2 : (T 1).re • T 1 + (T 1).im • T Complex.I = -1 := by
    rw [← h 1]
    conv_rhs => rw [hx (T 1)]
    rw [map_add, map_smul, map_smul]
  have h3 : T Complex.I = (-((T 1).im)⁻¹ : ℝ) • (1 + (T 1).re • T 1) := by
    have h4 : (T 1).im • T Complex.I = -(1 + (T 1).re • T 1) := by
      rw [neg_add, ← h2]; abel
    rw [neg_smul, ← smul_neg, ← h4, smul_smul, inv_mul_cancel₀ hne, one_smul]
  ext x
  rw [cs_apply, ← h3]
  conv_lhs => rw [hx x]
  rw [map_add, map_smul, map_smul]

private lemma contDiffAt_cs (e : ℂ) (he : e.im ≠ 0) : ContDiffAt ℝ ∞ cs e := by
  have h1 : ContDiffAt ℝ ∞ (fun e : ℂ => e.im) e := Complex.imCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun e : ℂ => e.re) e := Complex.reCLM.contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun e : ℂ => (-(e.im)⁻¹ : ℝ) • (1 + e.re • e)) e :=
    (h1.inv he).neg.smul (contDiffAt_const.add (h2.smul contDiffAt_id))
  exact ((contDiffAt_const (c := Complex.reCLM)).smulRight contDiffAt_id).add
    ((contDiffAt_const (c := Complex.imCLM)).smulRight h3)

/-- Two functions continuous at a point of the closure and equal on the set agree there. -/
private lemma eq_of_mem_closure {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X} {s : Set ℂ}
    {z : ℂ} (hz : z ∈ closure s) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : ∀ y ∈ s, f y = g y) : f z = g z := by
  haveI : (𝓝[s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  refine tendsto_nhds_unique (l := 𝓝[s] z) (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy using (h y hy).symm

private lemma mem_closure_puncturedDisk (Γ₀ : Finset ℂ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) : z ∈ closure (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
  have h1 : z ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hz.1
  have h2 : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have h3 := h2.inter_closure ⟨hz.2, h1⟩
  rwa [inter_comm] at h3

/-- The fibre block. -/
private def Ecl (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((fderiv ℝ Φ (z, 0)).inverse.comp ((Jt (Φ (z, 0))).comp
    ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))))

private lemma Ecl_apply (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z v : ℂ) :
    Ecl Φ Jt z v = (cj Φ Jt (z, 0) (0, v)).2 := rfl

private lemma contDiffAt_Ecl (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ)
    (h : ContDiffAt ℝ ∞ (cj Φ Jt) (z, 0)) : ContDiffAt ℝ ∞ (Ecl Φ Jt) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => cj Φ Jt (z, 0)) z :=
    ContDiffAt.comp z (g := cj Φ Jt) (f := fun z : ℂ => (z, (0 : ℂ))) h
      (contDiffAt_id.prodMk contDiffAt_const)
  exact (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℂ ℂ)).clm_comp
    (h1.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℂ ℂ)))

private lemma Ecl_sq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ)
    (h1 : cj Φ Jt (z, 0) (1, 0) = (Complex.I, 0))
    (h2 : ∀ x, cj Φ Jt (z, 0) (cj Φ Jt (z, 0) x) = -x) (v : ℂ) :
    Ecl Φ Jt z (Ecl Φ Jt z v) = -v := by
  have hI : cj Φ Jt (z, 0) (Complex.I, 0) = (-1, 0) := by
    rw [← h1, h2]; simp
  have hb : ∀ a : ℂ, (cj Φ Jt (z, 0) (a, 0)).2 = 0 := fun a => by
    have ha : ((a, 0) : ℂ × ℂ) = a.re • ((1, 0) : ℂ × ℂ) + a.im • ((Complex.I, 0) : ℂ × ℂ) := by
      refine Prod.ext ?_ (by simp)
      apply Complex.ext <;> simp
    rw [ha, map_add, map_smul, map_smul, h1, hI]; simp
  have h3 := congrArg Prod.snd (h2 (0, v))
  have h4 : cj Φ Jt (z, 0) (0, v) =
      ((cj Φ Jt (z, 0) (0, v)).1, 0) + (0, (cj Φ Jt (z, 0) (0, v)).2) := by simp
  rw [h4, map_add, Prod.snd_add, hb, zero_add] at h3
  simpa [Ecl_apply] using h3

end SOP

open SOP in
set_option maxHeartbeats 1000000 in
private theorem exists_isCRCoeff_graphChart_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ), IsCRCoeff Γ₀ σ E B ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v =
        ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z =
        fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
          (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) ∧
      ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
        cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K := by
  obtain ⟨hc, R, hR, hΦs, hbij, hΦ0, -⟩ := id hΦ
  obtain ⟨⟨hOo, hJs, hJsq⟩, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set Jt := Jtilde H J with hJt
  set D : Set ℂ := ball (0 : ℂ) R \ (Γ₀ : Set ℂ) with hD
  set Ω : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hΩ
  have hDo : IsOpen D := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hΩo : IsOpen Ω := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have h0c : (0 : ℂ) ∈ ball (0 : ℂ) c := mem_ball_self hc
  have hcD : closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ D :=
    diff_subset_diff_left (closedBall_subset_ball hR)
  have hΩc : Ω ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := diff_subset_diff_left ball_subset_closedBall
  have hΦat : ∀ z ∈ D, ContDiffAt ℝ ∞ Φ (z, 0) := fun z hz =>
    hΦs.contDiffAt ((hDo.prod isOpen_ball).mem_nhds ⟨hz, h0c⟩)
  have hcj : ∀ z ∈ D, ContDiffAt ℝ ∞ (cj Φ Jt) (z, 0) := fun z hz =>
    contDiffAt_cj Φ Jt _ (hΦat z hz) (hbij z hz 0 h0c).2
      (hJs.contDiffAt (hOo.mem_nhds (hbij z hz 0 h0c).1))
  have hEs : ∀ z ∈ D, ContDiffAt ℝ ∞ (Ecl Φ Jt) z := fun z hz => contDiffAt_Ecl Φ Jt z (hcj z hz)
  have hBs : ∀ z ∈ D, ContDiffAt ℝ ∞ (Bcl Φ Jt) z := fun z hz => contDiffAt_Bcl Φ Jt z (hcj z hz)
  have hsqΩ : ∀ z ∈ Ω, (Ecl Φ Jt z).comp (Ecl Φ Jt z) = -ContinuousLinearMap.id ℝ ℂ := by
    intro z hz
    have hzD := hcD (hΩc hz)
    have hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 z] u₀ :=
      Filter.eventually_of_mem (hΩo.mem_nhds hz) fun z' hz' => hΦ0 z' (hΩc hz')
    have hsq := hJsq _ (hbij z hzD 0 h0c).1
    have h1 := cj_one Φ Jt u₀ z ((hΦat z hzD).differentiableAt (by simp)) (hbij z hzD 0 h0c).2 hev
      (by rw [← hΦ0 z (hΩc hz)]; exact hsq) (hu₀ z hz).2
    ext v
    exact Ecl_sq Φ Jt z h1 (cj_sq Φ Jt _ (hbij z hzD 0 h0c).2 hsq) v
  have hsq : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v, Ecl Φ Jt z (Ecl Φ Jt z v) = -v := by
    intro z hz v
    have hcE := (hEs z (hcD hz)).continuousAt
    have h := eq_of_mem_closure (f := fun z => (Ecl Φ Jt z).comp (Ecl Φ Jt z))
      (g := fun _ => -ContinuousLinearMap.id ℝ ℂ) (mem_closure_puncturedDisk Γ₀ hz)
      (hcE.clm_comp hcE) continuousAt_const hsqΩ
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), (Ecl Φ Jt z 1).im ≠ 0 :=
    fun z hz => im_ne_zero_of_sq _ (hsq z hz)
  have hIc : ∀ z ∈ D, ContinuousAt (fun z => (Ecl Φ Jt z 1).im) z := fun z hz =>
    Complex.continuous_im.continuousAt.comp ((hEs z hz).continuousAt.clm_apply continuousAt_const)
  -- the sign
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 < (σ : ℝ) * (Ecl Φ Jt z 1).im := by
    have hpre : IsPreconnected Ω := isPreconnected_ball_diff Γ₀.finite_toSet.countable
    have hcont : ContinuousOn (fun z => (Ecl Φ Jt z 1).im) Ω := fun z hz =>
      (hIc z (hcD (hΩc hz))).continuousWithinAt
    have hone : (∀ z ∈ Ω, 0 < (Ecl Φ Jt z 1).im) ∨ ∀ z ∈ Ω, (Ecl Φ Jt z 1).im < 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
      obtain ⟨x, hx, hx0⟩ := hpre.intermediate_value ha hb hcont ⟨ha', hb'⟩
      exact hne x (hΩc hx) hx0
    have hcl : ∀ s : ℝ, (∀ z ∈ Ω, 0 ≤ s * (Ecl Φ Jt z 1).im) →
        ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 ≤ s * (Ecl Φ Jt z 1).im := by
      intro s hs z hz
      haveI : (𝓝[Ω] z).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_puncturedDisk Γ₀ hz)
      have ht : Tendsto (fun z => s * (Ecl Φ Jt z 1).im) (𝓝[Ω] z) (𝓝 (s * (Ecl Φ Jt z 1).im)) :=
        ((hIc z (hcD hz)).tendsto.mono_left nhdsWithin_le_nhds).const_mul s
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using hs y hy
    rcases hone with h | h
    · refine ⟨1, Or.inl rfl, fun z hz => lt_of_le_of_ne ?_ ?_⟩
      · exact_mod_cast hcl 1 (fun z hz => by rw [one_mul]; exact (h z hz).le) z hz
      · simpa using (hne z hz).symm
    · refine ⟨-1, Or.inr rfl, fun z hz => lt_of_le_of_ne ?_ ?_⟩
      · have := hcl (-1) (fun z hz => by linarith [h z hz]) z hz
        simpa using this
      · intro h0
        refine hne z hz ?_
        push_cast at h0
        linarith
  -- a larger disk
  obtain ⟨R', hR', hR'O⟩ : ∃ R' : ℝ, 1 < R' ∧ ∀ z ∈ ball (0 : ℂ) R' \ (Γ₀ : Set ℂ),
      z ∈ D ∧ 0 < (σ : ℝ) * (Ecl Φ Jt z 1).im := by
    set O : Set ℂ := {z | z ∈ D ∧ 0 < (σ : ℝ) * (Ecl Φ Jt z 1).im} with hO
    have hOop : IsOpen O := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hz'⟩
      exact Filter.inter_mem (hDo.mem_nhds hz)
        (((hIc z hz).const_mul (σ : ℝ)).eventually (lt_mem_nhds hz'))
    obtain ⟨d, hd, hdO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (hOop.union (isOpen_ball (x := (0 : ℂ)) (ε := 1))) (fun z hz => by
        by_cases hzΓ : z ∈ (Γ₀ : Set ℂ)
        · exact Or.inr (hΓ hzΓ)
        · exact Or.inl ⟨hcD ⟨hz, hzΓ⟩, hpos z ⟨hz, hzΓ⟩⟩)
    rw [thickening_closedBall hd zero_le_one] at hdO
    refine ⟨d + 1, by linarith, fun z hz => ?_⟩
    rcases hdO hz.1 with h | h
    · exact h
    · exact ⟨hcD (hΩc ⟨h, hz.2⟩), hpos z (hΩc ⟨h, hz.2⟩)⟩
  have himne : ∀ z : ℂ, 0 < (σ : ℝ) * (Ecl Φ Jt z 1).im → (Ecl Φ Jt z 1).im ≠ 0 := by
    intro z hz h; rw [h, mul_zero] at hz; exact lt_irrefl _ hz
  let E : ℂ → ℂ →L[ℝ] ℂ := fun z => cs (Ecl Φ Jt z 1)
  have hEeq : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), E z = Ecl Φ Jt z := fun z hz =>
    (eq_cs_of_sq _ (hsq z hz)).symm
  have hE's : ∀ z ∈ D, (Ecl Φ Jt z 1).im ≠ 0 → ContDiffAt ℝ ∞ E z := fun z hz h =>
    ContDiffAt.comp z (g := cs) (f := fun z => Ecl Φ Jt z 1) (contDiffAt_cs _ h)
      ((hEs z hz).clm_apply contDiffAt_const)
  refine ⟨σ, E, Bcl Φ Jt, ⟨hσ, R', hR', ?_, ?_, ?_⟩, ?_, fun z _ => rfl, ?_⟩
  · exact fun z hz => (hE's z (hR'O z hz).1 (himne z (hR'O z hz).2)).contDiffWithinAt
  · exact fun z hz => (hBs z (hR'O z hz).1).contDiffWithinAt
  · intro z hz
    refine ⟨cs_sq _ (himne z (hR'O z hz).2), ?_⟩
    show 0 < (σ : ℝ) * (cs (Ecl Φ Jt z 1) 1).im
    rw [cs_one]; exact (hR'O z hz).2
  · intro z hz v
    rw [hEeq z hz]; rfl
  · intro k
    obtain ⟨K, hK⟩ := exists_bound_iteratedFDeriv_graphChart_crCoeff H hH J hJ.1 e ρ Γ₀ u₀ hΓ c Φ hΦ k
    refine ⟨K, fun z hz => ⟨?_, (hK z hz).2⟩⟩
    have hkle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hit : iteratedFDeriv ℝ k E z = iteratedFDeriv ℝ k (Ecl Φ Jt) z := by
      refine eq_of_mem_closure (mem_closure_puncturedDisk Γ₀ hz)
        ((hE's z (hcD hz) (hne z hz)).continuousAt_iteratedFDeriv hkle)
        ((hEs z (hcD hz)).continuousAt_iteratedFDeriv hkle) fun y hy => ?_
      have hev : E =ᶠ[𝓝 y] Ecl Φ Jt :=
        Filter.eventually_of_mem (hΩo.mem_nhds hy) fun y' hy' => hEeq y' (hΩc hy')
      exact (hev.iteratedFDeriv ℝ k).self_of_nhds
    rw [hit]
    exact (hK z hz).1

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ), IsCRCoeff Γ₀ σ E B ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H J (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, v)))).2) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) ∧
      ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
        cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K :=
  exists_isCRCoeff_graphChart_aux H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the coefficients of the linearized graph
Cauchy–Riemann operator of a graph chart. Let `J` be a compatible structure on `ξ`, `J̃ = Jtilde H J`, and `Φ` a graph chart
around `(Γ₀, u₀)` with `u₀` `J̃`-holomorphic on the open unit disk minus `Γ₀`. There are smooth coefficients `E, B` of
a real Cauchy–Riemann operator, of some fibre orientation `σ`, such that on the closed unit disk minus `Γ₀`: `E z v` is the second
component of `DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, v)`; `B z` is the derivative at `b = 0` of the second
component of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`; and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded for
every order `k`, with `w = cylWeight Γ₀`. -/
theorem exists_isCRCoeff_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ), IsCRCoeff Γ₀ σ E B ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse (Jtilde H J (Φ (z, 0))
        (fderiv ℝ Φ (z, 0) (0, v)))).2) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) ∧
      ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
        cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K := by
  first
  | exact _root_.solution H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
