import Mathlib

section


open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace ContDiffAt

private theorem exists_nhds_measure_zero_not_injective_aux {E U W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hUW : Module.finrank ℝ U = Module.finrank ℝ W) {F : E × U → W} {p₀ : E × U}
    (hF : ContDiffAt ℝ 1 F p₀) (hs : Function.Surjective (fderiv ℝ F p₀)) :
    ∃ O ∈ 𝓝 p₀, μ {e | ∃ u, (e, u) ∈ O ∧ F (e, u) = F p₀ ∧
      ¬ Function.Injective fun w : U => fderiv ℝ F (e, u) (0, w)} = 0 := by
  set F' := fderiv ℝ F p₀ with hF'
  set N := LinearMap.ker (F' : E × U →ₗ[ℝ] W) with hN
  obtain ⟨C, hC⟩ : N.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional N
  have hrk : Module.finrank ℝ W + Module.finrank ℝ N = Module.finrank ℝ (E × U) := by
    have h := LinearMap.finrank_range_add_finrank_ker (F' : E × U →ₗ[ℝ] W)
    rwa [LinearMap.range_eq_top.2 hs, finrank_top] at h
  have hdN : Module.finrank ℝ E = Module.finrank ℝ N := by
    rw [Module.finrank_prod] at hrk; omega
  let A₀ : E × U →ₗ[ℝ] W × N := (F' : E × U →ₗ[ℝ] W).prod (C : E × U →ₗ[ℝ] N)
  have hA₀ : Function.Injective A₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : F' x = 0 := congrArg Prod.fst hx
    have h2 : C x = 0 := congrArg Prod.snd hx
    have h3 := hC ⟨x, h1⟩
    have h4 : C x = ⟨x, h1⟩ := h3
    rw [h2] at h4
    exact (congrArg Subtype.val h4).symm
  let A : (E × U) ≃L[ℝ] (W × N) := (LinearEquiv.ofInjectiveOfFinrankEq A₀ hA₀
    (by rw [Module.finrank_prod (M := W)]; exact hrk.symm)).toContinuousLinearEquiv
  let Φ : E × U → W × N := fun p => (F p, C p)
  have hΦ : ContDiffAt ℝ 1 Φ p₀ := hF.prodMk C.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (A : (E × U) →L[ℝ] (W × N)) p₀ := by
    have h := (hF.differentiableAt one_ne_zero).hasFDerivAt.prodMk (C.hasFDerivAt (x := p₀))
    exact h.congr_fderiv (by ext p <;> rfl)
  set Ψ := hΦ.localInverse hΦ' one_ne_zero with hΨ
  have hΨc : ContDiffAt ℝ 1 Ψ (Φ p₀) := hΦ.to_localInverse hΦ' one_ne_zero
  have hinv : ∀ᶠ p in 𝓝 p₀, Ψ (Φ p) = p :=
    (hΦ.hasStrictFDerivAt' hΦ' one_ne_zero).eventually_left_inverse
  have hF1 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ F p :=
    (hF.eventually (by simp)).mono fun p h => h.differentiableAt one_ne_zero
  have hΨ1 : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ Ψ (Φ p) :=
    hΦ.continuousAt.eventually ((hΨc.eventually (by simp)).mono
      fun p h => h.differentiableAt one_ne_zero)
  let L : E ≃L[ℝ] N := ContinuousLinearEquiv.ofFinrankEq hdN
  refine ⟨_, hinv.eventually_nhds.and (hF1.and hΨ1), ?_⟩
  let f : E → E := fun x => (Ψ (F p₀, L x)).1
  let f' : E → E →L[ℝ] E := fun x => (ContinuousLinearMap.fst ℝ E U).comp
    ((fderiv ℝ Ψ (F p₀, L x)).comp ((ContinuousLinearMap.inr ℝ W N).comp (L : E →L[ℝ] N)))
  let s : Set E := {x | DifferentiableAt ℝ Ψ (F p₀, L x) ∧ (f' x).det = 0}
  have hS : μ (f '' s) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := f') (fun x hx => ?_) fun x hx => hx.2
    have h1 : HasFDerivAt (fun x => ((F p₀, L x) : W × N))
        ((ContinuousLinearMap.inr ℝ W N).comp (L : E →L[ℝ] N)) x := by
      have := (hasFDerivAt_const (F p₀) x).prodMk (L.hasFDerivAt (x := x))
      exact this
    exact (((ContinuousLinearMap.fst ℝ E U).hasFDerivAt).comp x
      (hx.1.hasFDerivAt.comp x h1)).hasFDerivWithinAt
  refine measure_mono_null ?_ hS
  rintro e ⟨u, ⟨h1, h2, h3⟩, h0, hni⟩
  have hΦp : Φ (e, u) = (F p₀, L (L.symm (C (e, u)))) := by simp [Φ, h0]
  have hp : Ψ (Φ (e, u)) = (e, u) := h1.self_of_nhds
  refine ⟨L.symm (C (e, u)), ⟨by rw [← hΦp]; exact h3, ?_⟩, by
    change (Ψ (F p₀, L (L.symm (C (e, u))))).1 = e
    rw [← hΦp, hp]⟩
  have hni' : ∃ w : U, fderiv ℝ F (e, u) (0, w) = 0 ∧ w ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hni ?_
    intro a b hab
    have : fderiv ℝ F (e, u) (0, a - b) = 0 := by
      have e1 : ((0 : E), a - b) = (0, a) - (0, b) := by simp
      rw [e1, map_sub, sub_eq_zero]; exact hab
    exact sub_eq_zero.1 (hc _ this)
  obtain ⟨w, hw, hw0⟩ := hni'
  -- the differential of the inverse chart at the point
  have hd : (fderiv ℝ Ψ (Φ (e, u))).comp ((fderiv ℝ F (e, u)).prod C) =
      ContinuousLinearMap.id ℝ (E × U) := by
    have a1 : HasFDerivAt Φ ((fderiv ℝ F (e, u)).prod C) (e, u) :=
      h2.hasFDerivAt.prodMk C.hasFDerivAt
    have a2 := h3.hasFDerivAt.comp (e, u) a1
    have a3 : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ (E × U)) (e, u) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq h1
    exact a2.unique a3
  have hd2 : fderiv ℝ Ψ (Φ (e, u)) (0, C (0, w)) = (0, w) := by
    have := congrArg (fun T : (E × U) →L[ℝ] (E × U) => T (0, w)) hd
    simpa [hw] using this
  have hk : L.symm (C (0, w)) ≠ 0 := by
    intro h
    rw [ContinuousLinearEquiv.map_eq_zero_iff] at h
    rw [h] at hd2
    have : ((0 : E), w) = 0 := by rw [← hd2]; exact map_zero _
    exact hw0 (congrArg Prod.snd this)
  by_contra hdet
  have hinj : Function.Injective (f' (L.symm (C (e, u)))) :=
    ((f' (L.symm (C (e, u)))).toContinuousLinearEquivOfDetNeZero hdet).injective
  refine hk (hinj ?_)
  rw [map_zero]
  change (fderiv ℝ Ψ (F p₀, L (L.symm (C (e, u)))) (0, L (L.symm (C (0, w))))).1 = 0
  rw [← hΦp, L.apply_symm_apply, hd2]

end ContDiffAt

open ContDiffAt

private theorem solution {E U W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hUW : Module.finrank ℝ U = Module.finrank ℝ W) {F : E × U → W} {p₀ : E × U}
    (hF : ContDiffAt ℝ 1 F p₀) (hs : Function.Surjective (fderiv ℝ F p₀)) :
    ∃ O ∈ 𝓝 p₀, μ {e | ∃ u, (e, u) ∈ O ∧ F (e, u) = F p₀ ∧
      ¬ Function.Injective fun w : U => fderiv ℝ F (e, u) (0, w)} = 0 :=
  exists_nhds_measure_zero_not_injective_aux μ hUW hF hs

end

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace ContDiffAt

/-- Let `F : E × U → W` be `C¹` at `p₀` with surjective differential there, where `E`, `U`, `W` are
finite-dimensional and `dim U = dim W`. Then `p₀` has a neighbourhood `O` such that for almost every
parameter `e` the partial differential of `F` in `U` is injective at every point `(e, u) ∈ O` of the level
set of `F` through `p₀`. -/
theorem exists_nhds_measure_zero_not_injective {E U W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hUW : Module.finrank ℝ U = Module.finrank ℝ W) {F : E × U → W} {p₀ : E × U}
    (hF : ContDiffAt ℝ 1 F p₀) (hs : Function.Surjective (fderiv ℝ F p₀)) :
    ∃ O ∈ 𝓝 p₀, μ {e | ∃ u, (e, u) ∈ O ∧ F (e, u) = F p₀ ∧
      ¬ Function.Injective fun w : U => fderiv ℝ F (e, u) (0, w)} = 0 := by
  first
  | exact _root_.solution μ hUW hF hs
  | (apply _root_.solution <;> assumption)

end ContDiffAt
