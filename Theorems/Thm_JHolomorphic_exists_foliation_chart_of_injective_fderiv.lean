import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.Thm_SmoothInverse_exists_openPartialHomeomorph_of_contDiffOn

section


namespace Fol

private lemma injEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : Module.finrank ℝ X = Module.finrank ℝ Y) (L : X →L[ℝ] Y) (hL : ∀ v, L v = 0 → v = 0) :
    ∃ e : X ≃L[ℝ] Y, (e : X →L[ℝ] Y) = L :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq (L : X →ₗ[ℝ] Y)
    ((injective_iff_map_eq_zero _).2 hL) h).toContinuousLinearEquiv, by ext v; rfl⟩

private lemma cc_finrank : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

end Fol

open scoped ContDiff

/-- **From an immersed family of `J`-holomorphic discs to an adapted chart (dimension four).** Let `E` be
a real vector space of dimension four, `J : E → L(E, E)`, and `x₀ ∈ E` with `J(x₀)² = -1`. Let `f` be
`C^∞` on a neighbourhood `U` of `0` in `ℂ × ℂ`, with values in `O`, `f 0 = x₀`, `Df(0)` injective, and
`ζ ↦ f (ζ, w)` `J`-holomorphic for every `w`. Then there is a local diffeomorphism `Φ` from a
neighbourhood of `0` onto an open subset of `O` with `Φ 0 = x₀`, whose slices `ζ ↦ Φ (ζ, w)` are again
`J`-holomorphic and whose derivative at `0` is complex linear with respect to `J(x₀)`. -/
private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (x₀ : E) (hJ0 : ∀ v, J x₀ (J x₀ v) = -v)
    (f : ℂ × ℂ → E) (U : Set (ℂ × ℂ)) (hU : IsOpen U) (h0 : (0 : ℂ × ℂ) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = x₀) (hO : ∀ p ∈ U, f p ∈ O)
    (hinj : ∀ v, fderiv ℝ f 0 v = 0 → v = 0)
    (hol : ∀ p ∈ U, ∀ ζ : ℂ,
      fderiv ℝ f p (Complex.I * ζ, 0) = J (f p) (fderiv ℝ f p (ζ, 0))) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  obtain ⟨L, hL⟩ := Fol.injEquiv (Fol.cc_finrank.trans hdim.symm) (fderiv ℝ f 0) hinj
  have hL' : ∀ v, L v = fderiv ℝ f 0 v := fun v => congrArg (fun T => T v) hL
  set b : E := L (0, 1)
  have hol0 : ∀ ζ : ℂ, L (Complex.I * ζ, 0) = J x₀ (L (ζ, 0)) := fun ζ => by
    rw [hL', hL', hol 0 h0, hf0]
  let M : ℂ × ℂ →L[ℝ] E := (L : ℂ × ℂ →L[ℝ] E).comp ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    + ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight b
      + (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (J x₀ b))
  have hM : ∀ z w : ℂ, M (z, w) = L (z, 0) + (w.re • b + w.im • J x₀ b) := fun z w => rfl
  have hMI : ∀ v, M (Complex.I • v) = J x₀ (M v) := by
    rintro ⟨z, w⟩
    have : Complex.I • (z, w) = (Complex.I * z, Complex.I * w) := rfl
    rw [this, hM, hM, hol0]
    simp only [map_add, map_smul, hJ0, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    simp only [zero_mul, one_mul, zero_sub, zero_add, smul_neg, neg_smul]
    abel
  have hMinj : ∀ v, M v = 0 → v = 0 := by
    rintro ⟨z, w⟩ h
    have h2 : J x₀ (M (z, w)) = 0 := by rw [h, map_zero]
    rw [hM] at h
    rw [hM, map_add, ← hol0, map_add, map_smul, map_smul, hJ0] at h2
    have k : L (w.re • (z, 0) - w.im • (Complex.I * z, 0) + (w.re * w.re + w.im * w.im) • ((0:ℂ), (1:ℂ))) = 0 := by
      rw [map_add, map_sub, map_smul, map_smul, map_smul]
      have : w.re • (L (z, 0) + (w.re • b + w.im • J x₀ b)) - w.im • (L (Complex.I * z, 0) + (w.re • J x₀ b + w.im • -b)) = 0 := by
        rw [h, h2]; simp
      rw [← this]
      change _ + (w.re * w.re + w.im * w.im) • b = _
      module
    rw [ContinuousLinearEquiv.map_eq_zero_iff] at k
    have k2 := congrArg Prod.snd k
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero, zero_add, Prod.snd_zero] at k2
    have k3 : w.re * w.re + w.im * w.im = 0 := by
      have := congrArg Complex.re k2
      simpa using this
    have hw : w = 0 := by
      apply Complex.ext
      · change w.re = 0; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
      · change w.im = 0; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    subst hw
    simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero] at h
    exact L.map_eq_zero_iff.1 h
  obtain ⟨M', hM'⟩ := Fol.injEquiv (Fol.cc_finrank.trans hdim.symm) M hMinj
  let B : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := M'.trans L.symm
  have hLB : ∀ v, L (B v) = M v := fun v => by
    rw [← hM']; exact L.apply_symm_apply _
  have hB : ∀ z, B (z, 0) = (z, 0) := fun z => L.injective (by rw [hLB, hM]; simp)
  let U' : Set (ℂ × ℂ) := B ⁻¹' U
  have hU' : IsOpen U' := hU.preimage B.continuous
  have h0' : (0 : ℂ × ℂ) ∈ U' := by change B 0 ∈ U; rwa [map_zero]
  let h : ℂ × ℂ → E := fun p => f (B p)
  have hsm : ContDiffOn ℝ ∞ h U' := hf.comp B.contDiff.contDiffOn fun p hp => hp
  have hder : ∀ p ∈ U', HasFDerivAt h ((fderiv ℝ f (B p)).comp (B : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))) p := fun p hp =>
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p B.hasFDerivAt
  have hd0 : HasFDerivAt h (M' : (ℂ × ℂ) →L[ℝ] E) 0 := by
    have a := hder 0 h0'
    have : (fderiv ℝ f (B 0)).comp (B : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) = M' := by
      rw [hM', map_zero]; refine ContinuousLinearMap.ext fun v => ?_
      exact (hL' _).symm.trans (hLB v)
    rwa [this] at a
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := SmoothInverse.exists_openPartialHomeomorph_of_contDiffOn hU' hsm h0' M' hd0
  refine ⟨Φ, h2, ?_, ?_, ?_, h4, ?_, ?_⟩
  · rw [h1]; change f (B 0) = x₀; rw [map_zero, hf0]
  · intro y hy
    rw [← Φ.right_inv hy, h1]
    exact hO _ (h3 (Φ.map_target hy))
  · rw [h1]; exact hsm.mono h3
  · intro v; rw [h1, hd0.fderiv, hM']; exact hMI v
  · intro p hp ζ
    rw [h1, (hder p (h3 hp)).fderiv]
    change fderiv ℝ f (B p) (B _) = J (f (B p)) (fderiv ℝ f (B p) (B _))
    rw [hB, hB]; exact hol _ (h3 hp) ζ

end

namespace JHolomorphic

open scoped ContDiff

/-- **From an immersed family of `J`-holomorphic discs to an adapted chart (dimension four).** Let `E` be
a real vector space of dimension four, `J : E → L(E, E)`, and `x₀ ∈ E` with `J(x₀)² = -1`. Let `f` be
`C^∞` on a neighbourhood `U` of `0` in `ℂ × ℂ`, with values in `O`, `f 0 = x₀`, `Df(0)` injective, and
`ζ ↦ f (ζ, w)` `J`-holomorphic for every `w`. Then there is a local diffeomorphism `Φ` from a
neighbourhood of `0` onto an open subset of `O` with `Φ 0 = x₀`, whose slices `ζ ↦ Φ (ζ, w)` are again
`J`-holomorphic and whose derivative at `0` is complex linear with respect to `J(x₀)`. -/
theorem exists_foliation_chart_of_injective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (x₀ : E) (hJ0 : ∀ v, J x₀ (J x₀ v) = -v)
    (f : ℂ × ℂ → E) (U : Set (ℂ × ℂ)) (hU : IsOpen U) (h0 : (0 : ℂ × ℂ) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = x₀) (hO : ∀ p ∈ U, f p ∈ O)
    (hinj : ∀ v, fderiv ℝ f 0 v = 0 → v = 0)
    (hol : ∀ p ∈ U, ∀ ζ : ℂ,
      fderiv ℝ f p (Complex.I * ζ, 0) = J (f p) (fderiv ℝ f p (ζ, 0))) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℂ) E,
      (0 : ℂ × ℂ) ∈ Φ.source ∧ Φ 0 = x₀ ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ v : ℂ × ℂ, fderiv ℝ Φ 0 (Complex.I • v) = J x₀ (fderiv ℝ Φ 0 v)) ∧
      ∀ p ∈ Φ.source, ∀ ζ : ℂ,
        fderiv ℝ Φ p (Complex.I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  first
  | exact _root_.solution hdim J O x₀ hJ0 f U hU h0 hf hf0 hO hinj hol
  | (apply _root_.solution <;> assumption)

end JHolomorphic
