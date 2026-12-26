import Definitions.Def_JHolomorphic_Setting
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Theorems.Thm_SmoothInverse_exists_openPartialHomeomorph_of_contDiffOn
import Theorems.Thm_ComplexStructure_exists_continuousLinearEquiv_euclideanSpace
import Theorems.Thm_JHolomorphic_exists_smooth_family_dbar_eq
import Theorems.Thm_JHolomorphic_exists_foliation_chart_of_injective_fderiv

section


namespace Fol

section
private abbrev F := EuclideanSpace ℂ (Fin 2)

/-- `ℂ × ℂ` as a Euclidean space -/
private noncomputable def jC : (ℂ × ℂ) ≃L[ℂ] F :=
  (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.trans (EuclideanSpace.equiv (Fin 2) ℂ).symm
private noncomputable def jj : (ℂ × ℂ) ≃L[ℝ] F :=
  { (jC.toLinearEquiv.restrictScalars ℝ) with
    continuous_toFun := jC.continuous
    continuous_invFun := jC.symm.continuous }
private lemma jj_smul (v : ℂ × ℂ) : jj (Complex.I • v) = Complex.I • jj v := map_smul jC Complex.I v

private abbrev PP := ℂ × ℂ × ℝ

private lemma jj_vec (z w : ℂ) : jj (z, w) = !₂[z, w] := by
  ext i; fin_cases i <;> rfl

private lemma injEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : Module.finrank ℝ X = Module.finrank ℝ Y) (L : X →L[ℝ] Y) (hL : ∀ v, L v = 0 → v = 0) :
    ∃ e : X ≃L[ℝ] Y, (e : X →L[ℝ] Y) = L :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq (L : X →ₗ[ℝ] Y)
    ((injective_iff_map_eq_zero _).2 hL) h).toContinuousLinearEquiv, by ext v; rfl⟩

private lemma cc_finrank : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

open Metric Filter Topology JHolomorphic
open scoped ContDiff

private lemma dz0 (T : F →L[ℝ] F) : (0:ℝ) • T = 0 := ContinuousLinearMap.ext fun v => zero_smul ℝ (T v)
private lemma dz1 (c : ℝ) : c • (0 : F →L[ℝ] F) = 0 := ContinuousLinearMap.ext fun _ => smul_zero c

/-- multiplication by `i` -/
private noncomputable def iF : F →L[ℝ] F := (Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
private lemma iF_apply (v : F) : iF v = Complex.I • v := rfl

private theorem main {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (x₀ : E) (hx₀ : x₀ ∈ O) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  obtain ⟨hOo, hJs, hJ2⟩ := hJ
  have hJsq : ∀ x ∈ O, ∀ v, J x (J x v) = -v := fun x hx v => congrArg (fun T => T v) (hJ2 x hx)
  obtain ⟨e, he⟩ := ComplexStructure.exists_continuousLinearEquiv_euclideanSpace (n := 2) hdim (J x₀) (hJsq x₀ hx₀)
  let c : F → E := fun y => x₀ + e y
  have hc : ContDiff ℝ ∞ c := contDiff_const.add e.contDiff
  have hc0 : c 0 = x₀ := by simp [c]
  have hO' : IsOpen (c ⁻¹' O) := hOo.preimage hc.continuous
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO' 0 (by change c 0 ∈ O; rwa [hc0])
  let β : ContDiffBump (0 : F) := ⟨r/4, r/2, by positivity, by linarith⟩
  let Jt : F → F →L[ℝ] F := fun y => (e.symm : E →L[ℝ] F).comp ((J (c y)).comp (e : F →L[ℝ] E))
  let q0 : F → F →L[ℝ] F := fun y => β y • (iF - Jt y)
  have hJt : ContDiffOn ℝ ∞ Jt (c ⁻¹' O) :=
    contDiffOn_const.clm_comp ((hJs.comp hc.contDiffOn fun y hy => hy).clm_comp contDiffOn_const)
  have hq : ContDiff ℝ ∞ q0 := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport β
    · have : y ∈ c ⁻¹' O := by
        rw [β.tsupport_eq] at hy
        exact hrO (closedBall_subset_ball (by change r/2 < r; linarith) hy)
      exact β.contDiff.contDiffAt.smul (contDiffAt_const.sub (hJt.contDiffAt (hO'.mem_nhds this)))
    · have : q0 =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        change β z • _ = _
        rw [hz]; exact dz0 _
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hq0 : q0 0 = 0 := by
    have : iF - Jt 0 = 0 := by
      refine sub_eq_zero.2 (ContinuousLinearMap.ext fun v => ?_)
      change Complex.I • v = e.symm (J (c 0) (e v))
      rw [hc0, ← he, e.symm_apply_apply]
    change β 0 • _ = _
    rw [this]; exact dz1 _
  obtain ⟨δ, hδ, W, hW, hWz, hWe⟩ := JHolomorphic.exists_smooth_family_dbar_eq q0 hq hq0
  -- the family with its parameter
  let pr : PP →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ)))
  let pe : PP →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ))
  have h0b : (0 : PP) ∈ ball (0 : PP) δ := mem_ball_self hδ
  let emb : ℂ × ℂ →L[ℝ] PP := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0)
  have hdW : HasFDerivAt W (fderiv ℝ W 0) 0 :=
    ((hW.contDiffAt (isOpen_ball.mem_nhds h0b)).differentiableAt (by simp)).hasFDerivAt
  have hdW0 : ∀ v, fderiv ℝ W 0 (emb v) = jj v := by
    have h1 : HasFDerivAt (fun v => W (emb v)) ((fderiv ℝ W 0).comp emb) 0 := by
      have hdW' := hdW
      rw [← map_zero emb] at hdW'
      have := hdW'.comp 0 emb.hasFDerivAt
      rwa [map_zero] at this
    have h2 : (fun v => W (emb v)) =ᶠ[𝓝 0] fun v => jj v := by
      have : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), emb v ∈ ball (0 : PP) δ :=
        emb.continuous.continuousAt.eventually (by rw [map_zero]; exact isOpen_ball.mem_nhds h0b)
      filter_upwards [this] with v hv
      exact (hWz v.1 v.2 hv).trans (jj_vec v.1 v.2).symm
    have h3 := h1.unique (jj.hasFDerivAt.congr_of_eventuallyEq h2)
    exact fun v => congrArg (fun T => T v) h3
  let Ψ : PP → F × ℝ := fun p => (W p, pe p)
  have hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 δ) := hW.prodMk pe.contDiff.contDiffOn
  have hdΨ : ∀ p ∈ ball (0 : PP) δ, HasFDerivAt Ψ ((fderiv ℝ W p).prod pe) p := fun p hp =>
    ((hW.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.prodMk pe.hasFDerivAt
  have hemb : ∀ p : PP, pe p = 0 → p = emb (pr p) := fun p hp => by
    obtain ⟨a, b, t⟩ := p
    have : t = 0 := hp
    subst this; rfl
  have hfr : Module.finrank ℝ PP = Module.finrank ℝ (F × ℝ) := by
    rw [Module.finrank_prod (M' := ℝ), ← jj.toLinearEquiv.finrank_eq]
    simp [PP, Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨L, hL⟩ := injEquiv hfr ((fderiv ℝ W 0).prod pe) (fun v hv => by
    have h1 : pe v = 0 := congrArg Prod.snd hv
    have h2 : fderiv ℝ W 0 v = 0 := congrArg Prod.fst hv
    rw [hemb v h1, hdW0] at h2
    rw [hemb v h1, jj.map_eq_zero_iff.1 h2, map_zero])
  obtain ⟨Θ, hΘ, hΘ0, hΘs, hΘi, hΘd⟩ := SmoothInverse.exists_openPartialHomeomorph_of_contDiffOn isOpen_ball hΨ h0b L (by rw [hL]; exact hdΨ 0 h0b)
  have hΨ0 : Ψ 0 = 0 := by
    refine Prod.ext ?_ (map_zero pe)
    exact (hWz 0 0 h0b).trans ((jj_vec 0 0).symm.trans (map_zero jj))
  have hΘt : (0 : F × ℝ) ∈ Θ.target := by
    have := Θ.map_source hΘ0
    rwa [hΘ, hΨ0] at this
  -- choose the parameter
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, ((0 : F), ε) ∈ Θ.target := by
    have hct : Continuous fun ε : ℝ => ((0 : F), ε) := by fun_prop
    exact hct.continuousAt.eventually (Θ.open_target.mem_nhds hΘt)
  obtain ⟨ε, hεt, hεp⟩ := ((ev1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have hεp' : ε ≠ 0 := ne_of_gt hεp
  set P := Θ.symm (0, ε)
  have hPs : P ∈ Θ.source := Θ.map_target hεt
  have hPb : P ∈ ball (0 : PP) δ := hΘs hPs
  have hPv : Ψ P = (0, ε) := by rw [← hΘ]; exact Θ.right_inv hεt
  have hPW : W P = 0 := congrArg Prod.fst hPv
  have hPe : pe P = ε := congrArg Prod.snd hPv
  -- the recentred slice
  let s : ℂ × ℂ → PP := fun q => P + emb q
  have hs : ContDiff ℝ ∞ s := contDiff_const.add emb.contDiff
  have hsd : ∀ q, HasFDerivAt s emb q := fun q => emb.hasFDerivAt.const_add P
  have hs0 : s 0 = P := by simp [s]
  have hse : ∀ q, pe (s q) = ε := fun q => by
    change pe (P + emb q) = ε
    rw [map_add, hPe]; exact add_zero _
  let f : ℂ × ℂ → E := fun q => c (ε • W (s q))
  let U0 : Set (ℂ × ℂ) := s ⁻¹' ball 0 δ
  have hU0 : IsOpen U0 := isOpen_ball.preimage hs.continuous
  have hWs : ContDiffOn ℝ ∞ (fun q => ε • W (s q)) U0 :=
    ContDiffOn.const_smul ε (hW.comp (g := W) hs.contDiffOn fun q hq => hq)
  let U : Set (ℂ × ℂ) := U0 ∩ (fun q => ε • W (s q)) ⁻¹' ball 0 (r/4)
  have hU : IsOpen U := hWs.continuousOn.isOpen_inter_preimage hU0 isOpen_ball
  have h0U : (0 : ℂ × ℂ) ∈ U := by
    refine ⟨by change s 0 ∈ ball (0 : PP) δ; rwa [hs0], ?_⟩
    change ε • W (s 0) ∈ ball (0 : F) (r/4)
    rw [hs0, hPW, smul_zero]; exact mem_ball_self (by positivity)
  have hfd : ∀ q ∈ U, ∀ v, fderiv ℝ f q v = ε • e (fderiv ℝ W (s q) (emb v)) := by
    intro q hq v
    have h1 : HasFDerivAt W (fderiv ℝ W (s q)) (s q) :=
      ((hW.contDiffAt (isOpen_ball.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((e.hasFDerivAt.comp q ((h1.comp q (hsd q)).const_smul ε)).const_add x₀).fderiv
    change fderiv ℝ f q = _ at h2
    rw [h2]
    change e (ε • _) = _
    rw [map_smul]; rfl
  refine JHolomorphic.exists_foliation_chart_of_injective_fderiv hdim J O x₀ (hJsq x₀ hx₀) f U hU h0U ?_ ?_ ?_ ?_ ?_
  · exact hc.comp_contDiffOn (hWs.mono Set.inter_subset_left)
  · change c (ε • W (s 0)) = x₀
    rw [hs0, hPW, smul_zero, hc0]
  · intro q hq
    exact hrO (ball_subset_ball (by linarith) hq.2)
  · intro v hv
    rw [hfd 0 h0U, hs0, smul_eq_zero_iff_right hεp', e.map_eq_zero_iff] at hv
    obtain ⟨L', hL'⟩ := hΘd P hPs
    have h1 := hL'.unique (hdΨ P hPb)
    have h2 : L' (emb v) = 0 := by
      have : L' (emb v) = ((fderiv ℝ W P).prod pe) (emb v) := congrArg (fun T => T (emb v)) h1
      rw [this]; exact Prod.ext hv rfl
    exact congrArg pr (L'.map_eq_zero_iff.1 h2)
  · intro q hq ζ
    have hx : f q ∈ O := hrO (ball_subset_ball (by linarith) hq.2)
    set D := fderiv ℝ W (s q)
    have key : e (D (emb (Complex.I, 0))) = J (f q) (e (D (emb (1, 0)))) := by
      rcases hsq : s q with ⟨z, w, t⟩
      have ht : t = ε := by have := hse q; rw [hsq] at this; exact this
      subst ht
      have hmem : ((z, w, t) : PP) ∈ ball (0 : PP) δ := by rw [← hsq]; exact hq.1
      have hpde := hWe z w t hmem
      have hWd : HasFDerivAt W D (z, w, t) := by
        have := ((hW.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
        rwa [← hsq] at this ⊢
      have hline : HasFDerivAt (fun x : ℂ => ((x, w, t) : PP)) (ContinuousLinearMap.inl ℝ ℂ (ℂ × ℝ)) z :=
        hasFDerivAt_prodMk_left z (w, t)
      have h1 : fderiv ℝ (fun x : ℂ => W (x, w, t)) z = D.comp (ContinuousLinearMap.inl ℝ ℂ (ℂ × ℝ)) :=
        (HasFDerivAt.comp z hWd hline).fderiv
      have h3 : ∀ ζ : ℂ, fderiv ℝ (fun x : ℂ => W (x, w, t)) z ζ = D (emb (ζ, 0)) := by
        intro ζ; rw [h1]; rfl
      have hβ : β (t • W (s q)) = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hq.2)
      rw [h3, h3, ← hsq] at hpde
      change _ = (β (t • W (s q)) • (iF - Jt (t • W (s q)))) _ at hpde
      rw [hβ, one_smul] at hpde
      have h5 : D (emb (1, 0)) = -(Jt (t • W (s q)) (D (emb (Complex.I, 0)))) := by
        have a : D (emb (1, 0)) + Complex.I • D (emb (Complex.I, 0))
            = Complex.I • D (emb (Complex.I, 0)) - Jt (t • W (s q)) (D (emb (Complex.I, 0))) := hpde
        rw [eq_comm, ← sub_eq_zero] at a
        rw [← sub_eq_zero, ← neg_eq_zero, ← a]; abel
      have h6 : e (Jt (t • W (s q)) (D (emb (Complex.I, 0)))) = J (f q) (e (D (emb (Complex.I, 0)))) :=
        e.apply_symm_apply _
      rw [h5, map_neg, map_neg, h6, hJsq _ hx, neg_neg]
    rw [hfd q hq, hfd q hq, map_smul]
    congr 1
    have hz : ∀ z : ℂ, e (D (emb (z, 0))) = z.re • e (D (emb (1, 0))) + z.im • e (D (emb (Complex.I, 0))) := by
      intro z
      have : ((z, 0) : ℂ × ℂ) = z.re • ((1:ℂ), (0:ℂ)) + z.im • (Complex.I, (0:ℂ)) := by
        refine Prod.ext ?_ (by simp)
        apply Complex.ext <;> simp
      rw [this]; simp only [map_add, map_smul]
    rw [hz, hz ζ, map_add, map_smul, map_smul, key, hJsq _ hx]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
      smul_neg, neg_smul]
    abel
end

end Fol

open JHolomorphic
open Metric Filter Topology
open scoped ContDiff

/-- Smooth coordinates `(ζ, w)` near a point of an almost complex 4-manifold in which the discs
`w = const` are pseudoholomorphic. -/
private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (x₀ : E) (hx₀ : x₀ ∈ O) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  exact Fol.main hdim J O hJ x₀ hx₀

end

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Smooth coordinates `(ζ, w)` near a point of an almost complex 4-manifold in which the discs
`w = const` are pseudoholomorphic. -/
theorem exists_foliation_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (x₀ : E) (hx₀ : x₀ ∈ O) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  first
  | exact _root_.solution hdim J O hJ x₀ hx₀
  | (apply _root_.solution <;> assumption)

end JHolomorphic
