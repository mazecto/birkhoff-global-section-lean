import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Theorems.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_closedBall
import Theorems.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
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

/-! # Weighted bounds for the coefficients -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Nat

noncomputable section

namespace SOPB

open SOP

private abbrev A4 := (ℂ × ℂ) →L[ℝ] V 1
private abbrev M4 := (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)

private lemma natle (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top

private lemma fdb {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {X : E → F} {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hX : ContDiffOn ℝ ∞ X U) (hmaps : MapsTo X U V) {q : E}
    (hq : q ∈ U) {k : ℕ} {C D : ℝ} (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f (X q)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i X q‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => f (X y)) q‖ ≤ k ! * C * D ^ k := by
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k) (N := ∞) hf hX
    (by exact_mod_cast le_top) hV.uniqueDiffOn hU.uniqueDiffOn hmaps hq (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV (hmaps hq)]; exact hC i hi)
    (fun i hi1 hi => by rw [iteratedFDerivWithin_of_isOpen i hU hq]; exact hD i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen k hU hq] at key

/-- Composition with a continuous linear map on the right. -/
private lemma comp_right_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : G →L[ℝ] E) {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : G}
    (hx : g x ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f (g y)) x‖ ≤ ‖iteratedFDeriv ℝ k f (g x)‖ * ‖g‖ ^ k := by
  have hU' : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hU'.uniqueDiffOn hx (natle k)
  rw [iteratedFDerivWithin_of_isOpen k hU' hx, iteratedFDerivWithin_of_isOpen k hU hx] at h
  have h' : iteratedFDeriv ℝ k (fun y => f (g y)) x =
      (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap fun _ => g := h
  rw [h']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- Derivatives of `q ↦ f (z + w q)` at `0`. -/
private lemma norm_iteratedFDeriv_rescale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℂ → X) (z : ℂ) (w : ℝ) (hw : 0 < w) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun q : ℂ => f (z + (w : ℂ) * q)) 0‖ = w ^ k * ‖iteratedFDeriv ℝ k f z‖ := by
  let g : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 w hw.ne')
  have hg : ∀ q, g q = w • q := fun q => rfl
  have h := g.iteratedFDerivWithin_comp_right (fun q => f (z + q)) (s := univ) uniqueDiffOn_univ
    (x := 0) (mem_univ _) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero,
    iteratedFDeriv_comp_add_left, add_zero] at h
  have h' : iteratedFDeriv ℝ k (fun q : ℂ => f (z + (w : ℂ) * q)) 0 =
      w ^ k • iteratedFDeriv ℝ k f z := by
    have e1 : (fun q : ℂ => f (z + (w : ℂ) * q)) = (fun q => f (z + q)) ∘ g := by
      funext q; simp [hg, Complex.real_smul]
    rw [e1, h]
    ext m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.smul_apply]
    have e2 : (fun i : Fin k => (g : ℂ →L[ℝ] ℂ) (m i)) = fun i => (fun _ => w) i • m i := rfl
    rw [e2, ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [h', norm_smul, Real.norm_of_nonneg (by positivity)]

private lemma exists_bound_on_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q W : Set E} (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W) (i : ℕ) :
    ∃ B : ℝ, ∀ p ∈ Q, ‖iteratedFDeriv ℝ i f p‖ ≤ B := by
  refine hQ.exists_bound_of_continuousOn fun p hp => ?_
  exact ((hf.contDiffAt (hW.mem_nhds (hQW hp))).continuousAt_iteratedFDeriv
    (natle i)).continuousWithinAt

private lemma bijective_of_bound {A : A4} {C : ℝ} (h : ∀ v, ‖v‖ ≤ C * ‖A v‖) : Function.Bijective A := by
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    have := h v
    rw [hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hfr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
    simp [V, Complex.finrank_real_complex]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    hfr).1 hinj⟩

/-- Uniform bounds for the conjugated structure over charts of bounded geometry. -/
private lemma exists_bound_cj (Jt : V 1 → V 1 →L[ℝ] V 1) (hJt : ContDiffOn ℝ ∞ Jt {y | y ≠ 0}) (n : ℕ)
    (C : ℝ) : ∃ K : ℝ, ∀ (Ψ : ℂ × ℂ → V 1) (r : ℝ), 0 < r →
      (∀ p ∈ ball (0 : ℂ × ℂ) r, ContDiffAt ℝ ∞ Ψ p) →
      (∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i Ψ 0‖ ≤ C) → ‖Ψ 0‖ = 1 →
      (∀ v, ‖v‖ ≤ C * ‖fderiv ℝ Ψ 0 v‖) → ∀ k ≤ n, ‖iteratedFDeriv ℝ k (cj Ψ Jt) 0‖ ≤ K := by
  let F : A4 × V 1 → M4 := fun p => p.1.inverse.comp ((Jt p.2).comp p.1)
  let W : Set (A4 × V 1) := {p | p.1.IsInvertible ∧ p.2 ≠ 0}
  have hWo : IsOpen W := by
    have h1 : IsOpen {A : A4 | A.IsInvertible} := ContinuousLinearEquiv.isOpen
    exact (h1.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hF : ContDiffOn ℝ ∞ F W := fun p hp =>
    (contDiffAt_conj Jt hp.1 (hJt.contDiffAt (isOpen_ne.mem_nhds hp.2))).contDiffWithinAt
  let Q : Set (A4 × V 1) := {p | ‖p.1‖ ≤ C ∧ (∀ v, ‖v‖ ≤ C * ‖p.1 v‖) ∧ ‖p.2‖ = 1}
  have hQW : Q ⊆ W := fun p hp => ⟨isInvertible_of_bijective (bijective_of_bound hp.2.1), by
    intro h; have := hp.2.2; rw [h, norm_zero] at this; exact zero_ne_one this⟩
  have hQc : IsCompact Q := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter (isClosed_le continuous_fst.norm continuous_const) (IsClosed.inter ?_
        (isClosed_eq continuous_snd.norm continuous_const))
      have : {p : A4 × V 1 | ∀ v, ‖v‖ ≤ C * ‖p.1 v‖} = ⋂ v, {p | ‖v‖ ≤ C * ‖p.1 v‖} := by
        ext; simp
      show IsClosed {p : A4 × V 1 | ∀ v, ‖v‖ ≤ C * ‖p.1 v‖}
      rw [this]
      exact isClosed_iInter fun v => isClosed_le continuous_const
        (continuous_const.mul ((continuous_fst.clm_apply continuous_const).norm))
    · refine (isBounded_closedBall (x := (0 : A4 × V 1)) (r := max C 1)).subset fun p hp => ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le_max hp.1 hp.2.2.le
  have hb : ∀ i : ℕ, ∃ B : ℝ, ∀ p ∈ Q, ‖iteratedFDeriv ℝ i F p‖ ≤ B := fun i =>
    exists_bound_on_compact hQc hQW hWo hF i
  choose B hB using hb
  let B' : ℝ := ∑ i ∈ Finset.range (n + 1), |B i|
  have hB' : ∀ i ≤ n, ∀ p ∈ Q, ‖iteratedFDeriv ℝ i F p‖ ≤ B' := fun i hi p hp =>
    ((hB i p hp).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |B i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  let D : ℝ := max 1 C
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ k ∈ Finset.range (n + 1), k ! * B' * D ^ k, ?_⟩
  intro Ψ r hr hs hC h1 hinv k hk
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) r := mem_ball_self hr
  let X : ℂ × ℂ → A4 × V 1 := fun p => (fderiv ℝ Ψ p, Ψ p)
  have hXs : ContDiffOn ℝ ∞ X (ball 0 r) := fun p hp =>
    (((hs p hp).fderiv_right (m := ∞) (by simp)).prodMk (hs p hp)).contDiffWithinAt
  have hX0 : X 0 ∈ Q := by
    refine ⟨?_, hinv, h1⟩
    have := hC 1 (by omega)
    rwa [norm_iteratedFDeriv_one] at this
  have hUo : IsOpen (ball (0 : ℂ × ℂ) r ∩ X ⁻¹' W) := hXs.continuousOn.isOpen_inter_preimage isOpen_ball hWo
  have key := fdb (f := F) (X := X) hUo hWo hF (hXs.mono inter_subset_left) (fun p hp => hp.2)
    (q := 0) ⟨h0, hQW hX0⟩ (k := k) (C := B') (D := D) (fun i hi => hB' i (hi.trans hk) _ hX0) (by
      intro i hi1 hi
      have hp : iteratedFDeriv ℝ i X 0 =
          (iteratedFDeriv ℝ i (fderiv ℝ Ψ) 0).prod (iteratedFDeriv ℝ i Ψ 0) :=
        iteratedFDeriv_prodMk ((hs 0 h0).fderiv_right (m := ∞) (by simp)) (hs 0 h0) (natle i)
      rw [hp, ContinuousMultilinearMap.opNorm_prod, norm_iteratedFDeriv_fderiv]
      refine (max_le (hC _ (by omega)) (hC _ (by omega))).trans ((le_max_right 1 C).trans ?_)
      exact le_self_pow₀ (le_max_left 1 C) (by omega))
  refine (show ‖iteratedFDeriv ℝ k (cj Ψ Jt) 0‖ ≤ _ from key).trans ?_
  exact Finset.single_le_sum (f := fun k => (k ! : ℝ) * B' * D ^ k)
    (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- Conjugated structure of the rescaled chart. -/
private lemma cj_rescale (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z : ℂ) (w κ C : ℝ) (hw : 0 < w)
    (hκ : 0 < κ) (hJt : ∀ y, Jt (κ • y) = Jt y) (p : ℂ × ℂ)
    (hd : DifferentiableAt ℝ Φ (z + (w : ℂ) * p.1, p.2))
    (hinv : ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ (fun p : ℂ × ℂ => κ • Φ (z + (w : ℂ) * p.1, p.2)) p v‖)
    (x : ℂ × ℂ) :
    cj (fun p : ℂ × ℂ => κ • Φ (z + (w : ℂ) * p.1, p.2)) Jt p x =
      (w⁻¹ • (cj Φ Jt (z + (w : ℂ) * p.1, p.2) (w • x.1, x.2)).1,
        (cj Φ Jt (z + (w : ℂ) * p.1, p.2) (w • x.1, x.2)).2) := by
  let S : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (w • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hS : ∀ x, S x = (w • x.1, x.2) := fun x => rfl
  have ha : HasFDerivAt (fun p : ℂ × ℂ => (z + (w : ℂ) * p.1, p.2)) S p := by
    have e : (fun p : ℂ × ℂ => (z + (w : ℂ) * p.1, p.2)) = fun p => ((z, 0) : ℂ × ℂ) + S p := by
      funext p; simp [hS, Complex.real_smul]
    rw [e]
    exact S.hasFDerivAt.const_add _
  set a : ℂ × ℂ := (z + (w : ℂ) * p.1, p.2) with haa
  have hD : fderiv ℝ (fun p : ℂ × ℂ => κ • Φ (z + (w : ℂ) * p.1, p.2)) p =
      κ • (fderiv ℝ Φ a).comp S := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => Φ (z + (w : ℂ) * p.1, p.2)) ((fderiv ℝ Φ a).comp S) p :=
      HasFDerivAt.comp p (g := Φ) (f := fun p : ℂ × ℂ => (z + (w : ℂ) * p.1, p.2)) hd.hasFDerivAt ha
    exact (h1.const_smul κ).fderiv
  have hbΨ := bijective_of_bound hinv
  have hbΦ : Function.Bijective (fderiv ℝ Φ a) := by
    refine bijective_of_bound (C := max w 1 * (C * κ)) fun v => ?_
    have h := hinv (w⁻¹ • v.1, v.2)
    rw [hD] at h
    have e : S (w⁻¹ • v.1, v.2) = v := by
      rw [hS]; simp [smul_smul, hw.ne']
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e, norm_smul,
      Real.norm_of_nonneg hκ.le, ← mul_assoc] at h
    have h2 : ‖v‖ ≤ max w 1 * ‖((w⁻¹ • v.1, v.2) : ℂ × ℂ)‖ := by
      rw [Prod.norm_def]
      have hm : 0 ≤ max w 1 := le_max_of_le_right zero_le_one
      refine max_le ?_ ?_
      · have e1 : ‖v.1‖ = w * ‖w⁻¹ • v.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw.le), ← mul_assoc,
            mul_inv_cancel₀ hw.ne', one_mul]
        rw [e1]
        exact mul_le_mul (le_max_left _ _) (norm_fst_le ((w⁻¹ • v.1, v.2) : ℂ × ℂ)) (norm_nonneg _) hm
      · have := mul_le_mul (le_max_right w 1) (norm_snd_le ((w⁻¹ • v.1, v.2) : ℂ × ℂ)) (norm_nonneg _) hm
        simpa using this
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (le_max_of_le_right zero_le_one)
  set y := cj Φ Jt a (w • x.1, x.2) with hy
  have hDy : fderiv ℝ Φ a y = Jt (Φ a) (fderiv ℝ Φ a (w • x.1, x.2)) := by
    rw [hy]; simp only [cj, ContinuousLinearMap.comp_apply]; exact apply_inverse hbΦ _
  have key : fderiv ℝ (fun p : ℂ × ℂ => κ • Φ (z + (w : ℂ) * p.1, p.2)) p (w⁻¹ • y.1, y.2) =
      Jt (κ • Φ a) (fderiv ℝ (fun p : ℂ × ℂ => κ • Φ (z + (w : ℂ) * p.1, p.2)) p x) := by
    have e : S (w⁻¹ • y.1, y.2) = y := by rw [hS]; simp [smul_smul, hw.ne']
    rw [hD, hJt]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
    rw [e, hDy, hS, map_smul]
  show (fderiv ℝ _ p).inverse (Jt (κ • Φ a) (fderiv ℝ _ p x)) = _
  rw [← key, inverse_apply hbΨ]

/-- `M ↦ pr₂ ∘ M ∘ inr`. -/
private def L1 : M4 →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) (ℂ × ℂ)).flip (ContinuousLinearMap.inr ℝ ℂ ℂ))

/-- `M ↦ pr₂ (M (1, 0))`. -/
private def ev1 : M4 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((1, 0) : ℂ × ℂ))

/-- `T ↦ (b ↦ pr₂ (T (0, b) (1, 0)))`. -/
private def L2 : ((ℂ × ℂ) →L[ℝ] M4) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ M4 ℂ ev1).comp
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) M4).flip (ContinuousLinearMap.inr ℝ ℂ ℂ))

/-- Bound for `Λ ∘ f ∘ inl` at `0`. -/
private lemma bound_slice {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Λ : X →L[ℝ] Y) (k : ℕ) : ∃ N : ℝ, ∀ (f : ℂ × ℂ → X) (r : ℝ), 0 < r →
    ContDiffOn ℝ ∞ f (ball 0 r) → ∀ K : ℝ, ‖iteratedFDeriv ℝ k f 0‖ ≤ K →
    ‖iteratedFDeriv ℝ k (fun q : ℂ => Λ (f (q, 0))) 0‖ ≤ N * K := by
  refine ⟨‖Λ‖ * ‖ContinuousLinearMap.inl ℝ ℂ ℂ‖ ^ k, fun f r hr hf K hK => ?_⟩
  rw [mul_assoc, mul_comm (_ ^ k) K]
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) r := mem_ball_self hr
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ => f (q, 0)) 0 :=
    ContDiffAt.comp (0 : ℂ) (g := f) (f := fun q : ℂ => (q, (0 : ℂ)))
      (hf.contDiffAt (isOpen_ball.mem_nhds h0)) (contDiffAt_id.prodMk contDiffAt_const)
  refine (Λ.norm_iteratedFDeriv_comp_left h1 (natle k)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (comp_right_bound (ContinuousLinearMap.inl ℝ ℂ ℂ) isOpen_ball hf (x := 0)
    (by simpa using h0) k).trans ?_
  rw [map_zero]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

end SOPB

open SOP SOPB in
set_option maxHeartbeats 1000000 in
private theorem exists_bound_iteratedFDeriv_graphChart_crCoeff_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : ContDiff ℝ ∞ J) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ)
    (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (k : ℕ) :
    ∃ K : ℝ, ∀ z₁ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z₁ ^ k * ‖iteratedFDeriv ℝ k (fun z : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ Φ (z, 0)).inverse.comp ((Jtilde H J (Φ (z, 0))).comp
          ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))))) z₁‖ ≤ K ∧
      cylWeight Γ₀ z₁ ^ (k + 1) * ‖iteratedFDeriv ℝ k (fun z : ℂ => fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) z₁‖ ≤ K := by
  obtain ⟨hc, R, hR, hΦs, hbij, -⟩ := id hΦ
  obtain ⟨r, hr, hrc, hbd⟩ := graphChart_rescaled_bounds_closedBall H hH e ρ Γ₀ u₀ hΓ c Φ hΦ
  obtain ⟨C, hC1, hC⟩ := hbd (k + 2)
  set Jt := Jtilde H J with hJt
  have hJs : ContDiffOn ℝ ∞ Jt {y | y ≠ 0} := contDiffOn_jtilde_of_contDiff H hH J hJ
  obtain ⟨K, hK⟩ := exists_bound_cj Jt hJs (k + 1) C
  obtain ⟨N₁, hN₁⟩ := bound_slice L1 k
  obtain ⟨N₂, hN₂⟩ := bound_slice (X := (ℂ × ℂ) →L[ℝ] M4) (Y := ℂ →L[ℝ] ℂ) L2 k
  refine ⟨max (N₁ * K) (N₂ * K), fun z hz => ?_⟩
  have hw : 0 < cylWeight Γ₀ z := by
    unfold cylWeight
    refine Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 ?_)
    rintro rfl; exact hz.2 hw
  have hne : Φ (z, 0) ≠ 0 :=
    (hbij z ⟨closedBall_subset_ball hR hz.1, hz.2⟩ 0 (mem_ball_self hc)).1
  have hκ : 0 < ‖Φ (z, 0)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
  have hz' := hC z hz
  set w := cylWeight Γ₀ z with hwdef
  set κ := ‖Φ (z, 0)‖⁻¹ with hκdef
  let Ψ : ℂ × ℂ → V 1 := fun p => κ • Φ (z + (w : ℂ) * p.1, p.2)
  have hΨ00 : Ψ 0 ≠ 0 := by
    simp only [Ψ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    exact smul_ne_zero hκ.ne' hne
  obtain ⟨r', hr', hr'r, hΨne⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ p ∈ ball (0 : ℂ × ℂ) r', Ψ p ≠ 0 := by
    have hcont : ContinuousAt Ψ 0 := (hz' 0 (mem_ball_self hr)).2.2.1.continuousAt
    obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_ne hΨ00)
    exact ⟨min d r, lt_min hd hr, min_le_right _ _,
      fun p hp => hdb p (ball_subset_ball (min_le_left _ _) hp)⟩
  replace hz' := fun p (hp : p ∈ ball (0 : ℂ × ℂ) r') => hz' p (ball_subset_ball hr'r hp)
  clear hC hrc hr'r
  clear hr
  rename' hr' => hr
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) r' := mem_ball_self hr
  have hΨs : ∀ p ∈ ball (0 : ℂ × ℂ) r', ContDiffAt ℝ ∞ Ψ p := fun p hp => (hz' p hp).2.2.1
  have hΨ1 : ‖Ψ 0‖ = 1 := by
    simp only [Ψ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    rw [norm_smul, Real.norm_of_nonneg hκ.le, hκdef, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have hKΨ := hK Ψ r' hr hΨs (fun i hi => (hz' 0 h0).2.2.2.1 i hi) hΨ1 (hz' 0 h0).2.2.2.2
  have hscale : ∀ y, Jt (κ • y) = Jt y := fun y => jtilde_smul_of_pos H hH J y hκ
  have hcjΨ : ContDiffOn ℝ ∞ (cj Ψ Jt) (ball 0 r') := fun p hp => by
    have hb := bijective_of_bound (hz' p hp).2.2.2.2
    refine (contDiffAt_cj Ψ Jt p (hΨs p hp) hb (hJs.contDiffAt (isOpen_ne.mem_nhds ?_))).contDiffWithinAt
    exact hΨne p hp
  have hresc : ∀ p ∈ ball (0 : ℂ × ℂ) r', ∀ x : ℂ × ℂ, (cj Ψ Jt p x).2 =
      (cj Φ Jt (z + (w : ℂ) * p.1, p.2) (w • x.1, x.2)).2 := fun p hp x => by
    have := cj_rescale Φ Jt z w κ C hw hκ hscale p
      ((hz' p hp).2.1.differentiableAt (by simp)) (hz' p hp).2.2.2.2 x
    have h2 := congrArg Prod.snd this
    exact h2
  have hnear : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) r' := ball_mem_nhds 0 hr
  have hslice : ∀ q ∈ ball (0 : ℂ) r', ((q, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) r' := fun q hq => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    simpa using mem_ball_zero_iff.1 hq
  constructor
  · refine le_trans (le_of_eq ?_) ((hN₁ (cj Ψ Jt) r' hr hcjΨ K
      (hKΨ k (by omega))).trans (le_max_left _ _))
    rw [← norm_iteratedFDeriv_rescale _ z w hw k]
    congr 1
    refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ k).self_of_nhds
    filter_upwards [hnear] with q hq
    ext v
    have := hresc (q, 0) (hslice q hq) (0, v)
    simp only [smul_zero] at this
    exact this.symm
  · refine le_trans (le_of_eq ?_) ((hN₂ (fderiv ℝ (cj Ψ Jt)) r' hr
      (hcjΨ.fderiv_of_isOpen isOpen_ball (by simp)) K
      (by rw [norm_iteratedFDeriv_fderiv]; exact hKΨ (k + 1) le_rfl)).trans (le_max_right _ _))
    have hB : ∀ q ∈ ball (0 : ℂ) r', L2 (fderiv ℝ (cj Ψ Jt) (q, 0)) =
        w • fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z + (w : ℂ) * q, b)).inverse
          (Jt (Φ (z + (w : ℂ) * q, b)) (fderiv ℝ Φ (z + (w : ℂ) * q, b) (1, 0)))).2) 0 := by
      intro q hq
      have hd : HasFDerivAt (cj Ψ Jt) (fderiv ℝ (cj Ψ Jt) (q, 0)) (q, 0) :=
        ((hcjΨ.contDiffAt (isOpen_ball.mem_nhds (hslice q hq))).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (fun b : ℂ => cj Ψ Jt (q, b))
          ((fderiv ℝ (cj Ψ Jt) (q, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 :=
        HasFDerivAt.comp (0 : ℂ) hd (hasFDerivAt_prodMk_right q 0)
      have h2 : HasFDerivAt (fun b : ℂ => (cj Ψ Jt (q, b) (1, 0)).2)
          (L2 (fderiv ℝ (cj Ψ Jt) (q, 0))) 0 :=
        HasFDerivAt.comp (0 : ℂ) ev1.hasFDerivAt h1
      rw [← h2.fderiv]
      have hev : (fun b : ℂ => (cj Ψ Jt (q, b) (1, 0)).2) =ᶠ[𝓝 0]
          fun b => w • (cj Φ Jt (z + (w : ℂ) * q, b) (1, 0)).2 := by
        have hb : ∀ᶠ b in 𝓝 (0 : ℂ), ((q, b) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) r' :=
          (by fun_prop : Continuous fun b : ℂ => ((q, b) : ℂ × ℂ)).continuousAt.eventually_mem
            (isOpen_ball.mem_nhds (hslice q hq))
        filter_upwards [hb] with b hb
        rw [hresc (q, b) hb (1, 0)]
        have e : ((w • (1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = w • ((1, 0) : ℂ × ℂ) := by simp
        show (cj Φ Jt (z + (w : ℂ) * q, b) (w • (1 : ℂ), 0)).2 = _
        rw [e, map_smul, Prod.smul_snd]
      rw [hev.fderiv_eq]
      exact congrFun (fderiv_const_smul_of_field (𝕜 := ℝ)
        (f := fun b : ℂ => (cj Φ Jt (z + (w : ℂ) * q, b) (1, 0)).2) w) 0
    have hs : iteratedFDeriv ℝ k (fun q : ℂ => L2 (fderiv ℝ (cj Ψ Jt) (q, 0))) 0 =
        iteratedFDeriv ℝ k (fun q : ℂ => w • (fun z : ℂ => fderiv ℝ (fun b : ℂ =>
          ((fderiv ℝ Φ (z, b)).inverse (Jt (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
            (z + (w : ℂ) * q)) 0 := by
      refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ k).self_of_nhds
      filter_upwards [hnear] with q hq using hB q hq
    rw [hs]
    have hzD : z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := ⟨closedBall_subset_ball hR hz.1, hz.2⟩
    have hΦat : ContDiffAt ℝ ∞ Φ (z, 0) := hΦs.contDiffAt
      (((isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball).mem_nhds
        ⟨hzD, mem_ball_self hc⟩)
    have hBs : ContDiffAt ℝ ∞ (Bcl Φ Jt) z := contDiffAt_Bcl Φ Jt z (contDiffAt_cj Φ Jt _ hΦat
      (hbij z hzD 0 (mem_ball_self hc)).2 (hJs.contDiffAt (isOpen_ne.mem_nhds hne)))
    have e1 := norm_iteratedFDeriv_rescale (fun y => w • Bcl Φ Jt y) z w hw k
    have e2 : iteratedFDeriv ℝ k (fun y => w • Bcl Φ Jt y) z = w • iteratedFDeriv ℝ k (Bcl Φ Jt) z :=
      iteratedFDeriv_const_smul_apply' (hBs.of_le (natle k))
    rw [e2, norm_smul, Real.norm_of_nonneg hw.le, ← mul_assoc, ← pow_succ] at e1
    exact e1.symm

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : ContDiff ℝ ∞ J) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ)
    (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (k : ℕ) :
    ∃ K : ℝ, ∀ z₁ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z₁ ^ k * ‖iteratedFDeriv ℝ k (fun z : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ Φ (z, 0)).inverse.comp ((Jtilde H J (Φ (z, 0))).comp
          ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))))) z₁‖ ≤ K ∧
      cylWeight Γ₀ z₁ ^ (k + 1) * ‖iteratedFDeriv ℝ k (fun z : ℂ => fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) z₁‖ ≤ K :=
  exists_bound_iteratedFDeriv_graphChart_crCoeff_aux H hH J hJ e ρ Γ₀ u₀ hΓ c Φ hΦ k

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounds near the punctures for the coefficients of the
linearized graph Cauchy–Riemann operator. Let `Φ` be a graph chart around `(Γ₀, u₀)`, `J` a smooth field,
`J̃ = Jtilde H J` and `w = cylWeight Γ₀`. Let `E z a` be the second component of `DΦ(z, 0)⁻¹ J̃(Φ (z, 0)) DΦ(z, 0) (0, a)`, and
`B z` the derivative at `b = 0` of the second component of `DΦ(z, b)⁻¹ J̃(Φ (z, b)) DΦ(z, b) (1, 0)`. Then, for every order `k`,
`w^k ‖D^k E‖` and `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀`. -/
theorem exists_bound_iteratedFDeriv_graphChart_crCoeff (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : ContDiff ℝ ∞ J) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ)
    (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (k : ℕ) :
    ∃ K : ℝ, ∀ z₁ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z₁ ^ k * ‖iteratedFDeriv ℝ k (fun z : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ Φ (z, 0)).inverse.comp ((Jtilde H J (Φ (z, 0))).comp
          ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))))) z₁‖ ≤ K ∧
      cylWeight Γ₀ z₁ ^ (k + 1) * ‖iteratedFDeriv ℝ k (fun z : ℂ => fderiv ℝ (fun b : ℂ => ((fderiv ℝ Φ (z, b)).inverse
        (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0) z₁‖ ≤ K := by
  first
  | exact _root_.solution H hH J hJ e ρ Γ₀ u₀ hΓ c Φ hΦ k
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
