import Mathlib
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow

section


set_option autoImplicit false

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
section inv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
/-- local inverse of a smooth map with injective derivative between spaces of equal dimension -/
private theorem ob_local_inv (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ContDiffAt ℝ ∞ h.symm (f a) := by
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f a).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : E →L[ℝ] F) a := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f a := by ext v; rfl
    rw [this]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hf.toOpenPartialHomeomorph f hL (by simp), hf.mem_toOpenPartialHomeomorph_source hL (by simp),
    hf.toOpenPartialHomeomorph_coe hL (by simp), ?_⟩
  exact hf.to_localInverse hL (by simp)

end inv
section flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end flow
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- an odd bounded increasing function -/
private noncomputable def obk (x : ℝ) : ℝ := x / (2 * Real.sqrt (1 + x ^ 2))

private theorem obk_smooth : ContDiff ℝ ∞ obk := by
  have h : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  have : ContDiff ℝ ∞ fun x : ℝ => Real.sqrt (1 + x ^ 2) := (contDiff_const.add (contDiff_id.pow 2)).sqrt h
  exact contDiff_id.div (contDiff_const.mul this) fun x => by positivity

private theorem obk_neg (x : ℝ) : obk (-x) = -obk x := by simp [obk, neg_div]

private theorem obk_zero : obk 0 = 0 := by simp [obk]

private theorem obk_abs (x : ℝ) : |obk x| < 1 / 2 := by
  have h : |x| < Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  rw [obk, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (1 + x ^ 2)), div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem obk_deriv (x : ℝ) : 0 < deriv obk x := by
  have h2 : 0 < 1 + x ^ 2 := by positivity
  have h3 : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x := by
    have := ((hasDerivAt_pow 2 x).const_add 1).sqrt h2.ne'
    simpa using this
  have h4 : HasDerivAt obk _ x := (hasDerivAt_id' x).div (h1.const_mul 2) (by positivity)
  rw [h4.deriv]
  refine div_pos ?_ (by positivity)
  have h5 := Real.sq_sqrt h2.le
  have : 1 * (2 * Real.sqrt (1 + x ^ 2)) - x * (2 * (2 * x / (2 * Real.sqrt (1 + x ^ 2)))) = 2 / Real.sqrt (1 + x ^ 2) := by
    field_simp; rw [h5]; ring
  rw [this]; positivity

private theorem obk_pos {x : ℝ} (h : 0 < x) : 0 < obk x := by unfold obk; positivity

/-- the blending weight -/
private noncomputable def obs (a b : ℝ) : ℝ := Real.smoothTransition (3 * a / (a + b) - 1)

/-- the phase of a point with backward crossing time `a` and forward crossing time `b` -/
private noncomputable def obκ (q : ℝ × ℝ) : ℝ := obk q.1 * (1 - obs q.1 q.2) + (1 - obk q.2) * obs q.1 q.2

private theorem obκ_smooth {q : ℝ × ℝ} (h : 0 < q.1 + q.2) : ContDiffAt ℝ ∞ obκ q := by
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => obs q.1 q.2) q :=
    Real.smoothTransition.contDiff.contDiffAt.comp q (((contDiffAt_const.mul contDiffAt_fst).div (contDiffAt_fst.add contDiffAt_snd) h.ne').sub contDiffAt_const)
  exact ((obk_smooth.contDiffAt.comp q contDiffAt_fst).mul (contDiffAt_const.sub hs)).add
    ((contDiffAt_const.sub (obk_smooth.contDiffAt.comp q contDiffAt_snd)).mul hs)

private theorem obκ_left {a b : ℝ} (h : 0 < a + b) (h1 : 3 * a ≤ a + b) : obκ (a, b) = obk a := by
  have : obs a b = 0 := Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one h]; exact h1)
  simp [obκ, this]

private theorem obκ_right {a b : ℝ} (h : 0 < a + b) (h1 : 3 * b ≤ a + b) : obκ (a, b) = 1 - obk b := by
  have : obs a b = 1 := Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ h]; linarith)
  simp [obκ, this]

private theorem obκ_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : obκ (a, b) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 ≤ obs a b := Real.smoothTransition.nonneg _
  have h2 : obs a b ≤ 1 := Real.smoothTransition.le_one _
  have h3 := (abs_lt.1 (obk_abs a)).2; have h4 := (abs_lt.1 (obk_abs b)).2
  have h5 := obk_pos ha; have h6 := obk_pos hb
  simp only [obκ]
  rcases h1.lt_or_eq with h | h
  · constructor <;> nlinarith
  · rw [← h]; constructor <;> linarith

private theorem ob_st_deriv (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg

private theorem obκ_deriv {a b : ℝ → ℝ} {a' b' x : ℝ} (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (ha' : 0 < a') (hb' : b' < 0)
    (h0 : 0 ≤ a x) (h1 : 0 ≤ b x) (h : 0 < a x + b x) : 0 < deriv (fun x => obκ (a x, b x)) x := by
  set u := 3 * a x / (a x + b x) - 1 with hu
  have hq : HasDerivAt (fun x => 3 * a x / (a x + b x) - 1) (3 * (a' * b x - a x * b') / (a x + b x) ^ 2) x := by
    refine (((ha.const_mul 3).div (ha.add hb) h.ne').sub_const 1).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  have hs : HasDerivAt (fun x => obs (a x) (b x)) (deriv Real.smoothTransition u * (3 * (a' * b x - a x * b') / (a x + b x) ^ 2)) x :=
    ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) u).hasDerivAt.comp x hq
  have hka : HasDerivAt (fun x => obk (a x)) (deriv obk (a x) * a') x := ((obk_smooth.differentiable (by simp)) _).hasDerivAt.comp x ha
  have hkb : HasDerivAt (fun x => obk (b x)) (deriv obk (b x) * b') x := ((obk_smooth.differentiable (by simp)) _).hasDerivAt.comp x hb
  have H := (hka.mul (hs.const_sub 1)).add ((hkb.const_sub 1).mul hs)
  have H' : HasDerivAt (fun x => obκ (a x, b x)) _ x := H
  rw [H'.deriv]
  have s0 : 0 ≤ obs (a x) (b x) := Real.smoothTransition.nonneg _
  have s1 : obs (a x) (b x) ≤ 1 := Real.smoothTransition.le_one _
  have k1 := (abs_lt.1 (obk_abs (a x))).2; have k2 := (abs_lt.1 (obk_abs (b x))).2
  have d1 := mul_pos (obk_deriv (a x)) ha'
  have d2 := mul_neg_of_pos_of_neg (obk_deriv (b x)) hb'
  set T := deriv Real.smoothTransition u * (3 * (a' * b x - a x * b') / (a x + b x) ^ 2) with hT
  have hT0 : 0 ≤ T := by
    refine mul_nonneg (ob_st_deriv _) (div_nonneg ?_ (by positivity))
    nlinarith [mul_nonneg ha'.le h1, mul_nonneg h0 (neg_nonneg.2 hb'.le)]
  have : 0 < deriv obk (a x) * a' * (1 - obs (a x) (b x)) + -(deriv obk (b x) * b') * obs (a x) (b x) := by
    rcases s1.lt_or_eq with h | h
    · nlinarith [mul_pos d1 (sub_pos.2 h), mul_nonneg (neg_nonneg.2 d2.le) s0]
    · rw [h]; nlinarith
  nlinarith [mul_nonneg hT0 (by linarith : 0 ≤ 1 - obk (b x) - obk (a x))]

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the local inverse is smooth near the image point -/
private theorem ob_local_inv' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiff ℝ ∞ f) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ h.symm y := by
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv hdim (hf.contDiffAt (x := a)) hinj
  refine ⟨h, h1, h2, ?_⟩
  have h4 : h.symm (f a) = a := by have := h.left_inv h1; rwa [h2] at this
  have ho : ∀ᶠ x in 𝓝 a, Function.Injective (fderiv ℝ f x) :=
    (hf.continuous_fderiv (by simp)).continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have ho' : ∀ᶠ y in 𝓝 (f a), Function.Injective (fderiv ℝ f (h.symm y)) := by
    have ho2 : ∀ᶠ x in 𝓝 (h.symm (f a)), Function.Injective (fderiv ℝ f x) := by rw [h4]; exact ho
    exact h3.continuousAt.eventually ho2
  have ht : h.target ∈ 𝓝 (f a) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2] at this)
  filter_upwards [ho', ht] with y hy hyt
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f (h.symm y)).toLinearMap hy hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (h.symm y) := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f (h.symm y) := by ext v; rfl
    rw [this, h2]; exact (hf.differentiable (by simp) _).hasFDerivAt
  exact h.contDiffAt_symm hyt hL (by rw [h2]; exact hf.contDiffAt)

/-- a global section `e(ℂ)` of the Reeb flow on `S \ Q` -/
private structure Sec (H : V 1 → ℝ) (Q : Set (V 1)) (Φ : ℝ → V 1 → V 1) (e : ℂ → V 1) : Prop where
  star : IsStrictlyStarShapedLevel H
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Φ p.1 p.2)
  zero : ∀ x, Φ 0 x = x
  grp : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  lev : ∀ t x, H (Φ t x) = H x
  der : ∀ t, ∀ x, H x = 1 → HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t
  inv : ∀ s y, y ∉ Q → Φ s y ∉ Q
  esm : ContDiff ℝ ∞ e
  mem : ∀ z, H (e z) = 1
  nQ : ∀ z, e z ∉ Q
  inj : Function.Injective e
  tr : ∀ z v (β : ℝ), fderiv ℝ e z v + β • reeb H (e z) = 0 → v = 0 ∧ β = 0
  emb : ∀ z₀, ∀ W ∈ 𝓝 z₀, ∃ N ∈ 𝓝 (e z₀), ∀ z, e z ∈ N → z ∈ W
  cl : ∀ y, H y = 1 → y ∉ Q → y ∉ range e → ∃ N ∈ 𝓝 y, ∀ z, e z ∉ N
  fwd : ∀ y, H y = 1 → y ∉ Q → ∃ s > 0, Φ s y ∈ range e
  bwd : ∀ y, H y = 1 → y ∉ Q → ∃ s < 0, Φ s y ∈ range e

private theorem finrank_V1 : Module.finrank ℝ (V 1) = 4 := by simp [V]

private theorem star_ne {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1} (h : H y = 1) : y ≠ 0 := by
  rintro rfl; have := hH.2.2 0 h; simp at this

private theorem star_scale {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1} {c : ℝ} (hc : 0 < c) (h : H y = 1) (h' : H (c • y) = 1) :
    c = 1 :=
  (hH.2.1 y (star_ne hH h)).unique ⟨hc, h'⟩ ⟨one_pos, by rwa [one_smul]⟩

/-- A smooth curve in the level has velocity in `ker dH`. -/
private theorem star_tangent {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V 1} {f' : E →L[ℝ] V 1} {x : E} (hf : HasFDerivAt f f' x) (h : ∀ x, H (f x) = 1) (v : E) : fderiv ℝ H (f x) (f' v) = 0 := by
  have h1 := ((hH.1.differentiable (by simp)) (f x)).hasFDerivAt.comp x hf
  have h2 : (H ∘ f) = fun _ => 1 := funext h
  rw [h2] at h1
  have := h1.unique (hasFDerivAt_const (1 : ℝ) x)
  exact DFunLike.congr_fun this v

namespace Sec
variable {H : V 1 → ℝ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1}
private theorem loc (S : Sec H Q Φ e) (z₀ : ℂ) : ∃ (ζ : V 1 → ℂ) (σ : V 1 → ℝ), (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ ζ y) ∧ (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ σ y) ∧
    ζ (e z₀) = z₀ ∧ σ (e z₀) = 0 ∧ (∀ᶠ y in 𝓝 (e z₀), H y = 1 → Φ (σ y) (e (ζ y)) = y) ∧
    ∀ᶠ q : ℂ × ℝ in 𝓝 (z₀, 0), σ (Φ q.2 (e q.1)) = q.2 ∧ ζ (Φ q.2 (e q.1)) = q.1 := by
  let m : ℝ × ℂ × ℝ → V 1 := fun q => q.1 • Φ q.2.2 (e q.2.1)
  have hm : ContDiff ℝ ∞ m := contDiff_fst.smul (S.sm.comp ((contDiff_snd.comp contDiff_snd).prodMk
    (S.esm.comp (contDiff_fst.comp contDiff_snd))))
  have m0 : m (1, z₀, 0) = e z₀ := by simp [m, S.zero]
  -- the derivative of `m` at the base point
  have hd : ∀ γ v β, fderiv ℝ m (1, z₀, 0) (γ, v, β) = γ • e z₀ + (fderiv ℝ e z₀ v + β • reeb H (e z₀)) := by
    intro γ v β
    have hD := (hm.differentiable (by simp) (1, z₀, 0)).hasFDerivAt
    set D := fderiv ℝ m (1, z₀, 0)
    have a1 : D (1, 0, 0) = e z₀ := by
      have h1 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun c : ℝ => ((c, z₀, 0) : ℝ × ℂ × ℝ)) hD
        ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
      have h2 : HasDerivAt (fun c : ℝ => c • e z₀) (e z₀) 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (e z₀)
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
      simp [m, S.zero]
    have a2 : D (0, v, 0) = fderiv ℝ e z₀ v := by
      have h1 := HasFDerivAt.comp z₀ (f := fun z : ℂ => ((1, z, 0) : ℝ × ℂ × ℝ)) hD
        ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))
      have h2 : (m ∘ fun z : ℂ => ((1, z, 0) : ℝ × ℂ × ℝ)) = e := by ext1 z; simp [m, S.zero]
      rw [h2] at h1
      rw [h1.fderiv]; simp
    have a3 : D (0, 0, 1) = reeb H (e z₀) := by
      have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((1, z₀, s) : ℝ × ℂ × ℝ)) hD
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))
      have h2 := S.der 0 (e z₀) (S.mem _)
      rw [S.zero] at h2
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
      simp [m]
    have : ((γ, v, β) : ℝ × ℂ × ℝ) = γ • (1, 0, 0) + ((0, v, 0) + β • (0, 0, 1)) := by simp
    rw [this, map_add, map_add, map_smul, map_smul, a1, a2, a3]
  have hinj : Function.Injective (fderiv ℝ m (1, z₀, 0)) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨γ, v, β⟩ h
    rw [hd] at h
    have h1 := congrArg (fderiv ℝ H (e z₀)) h
    have t1 := star_tangent S.star (S.esm.differentiable (by simp) z₀).hasFDerivAt S.mem v
    have t2 : fderiv ℝ H (e z₀) (reeb H (e z₀)) = 0 := by
      have h2 := S.der 0 (e z₀) (S.mem _)
      have := star_tangent S.star h2.hasFDerivAt (fun s => by rw [S.lev]; exact S.mem _) 1
      simpa [S.zero] using this
    rw [map_add, map_add, map_smul, map_smul, t1, t2, smul_zero, add_zero, add_zero, map_zero, smul_eq_mul] at h1
    have h3 : γ = 0 := (mul_eq_zero.1 h1).resolve_right (S.star.2.2 _ (S.mem _)).ne'
    subst h3
    rw [zero_smul, zero_add] at h
    obtain ⟨rfl, rfl⟩ := S.tr _ _ _ h
    rfl
  have hdim : Module.finrank ℝ (ℝ × ℂ × ℝ) = Module.finrank ℝ (V 1) := by
    rw [finrank_V1]; simp [Complex.finrank_real_complex]
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv' hdim hm hinj
  rw [m0] at h3
  have h4 : h.symm (e z₀) = (1, z₀, 0) := by
    have := h.left_inv h1; rwa [h2, m0] at this
  have hc : ContinuousAt h.symm (e z₀) := h3.self_of_nhds.continuousAt
  refine ⟨fun y => (h.symm y).2.1, fun y => (h.symm y).2.2, h3.mono fun y hy => contDiffAt_fst.comp _ (contDiffAt_snd.comp _ hy),
    h3.mono fun y hy => contDiffAt_snd.comp _ (contDiffAt_snd.comp _ hy), by simp [h4], by simp [h4], ?_, ?_⟩
  · have ht : h.target ∈ 𝓝 (e z₀) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2, m0] at this)
    have hp : ∀ᶠ y in 𝓝 (e z₀), 0 < (h.symm y).1 := (continuousAt_fst.comp hc).eventually (lt_mem_nhds (by simp [h4]))
    filter_upwards [ht, hp] with y hy hy2 hy3
    have h5 := h.right_inv hy
    rw [h2] at h5
    have h6 : (h.symm y).1 • Φ (h.symm y).2.2 (e (h.symm y).2.1) = y := h5
    have h7 : (h.symm y).1 = 1 := star_scale S.star hy2 (y := Φ (h.symm y).2.2 (e (h.symm y).2.1)) (by rw [S.lev]; exact S.mem _) (by rw [h6]; exact hy3)
    rwa [h7, one_smul] at h6
  · have hc2 : ContinuousAt (fun q : ℂ × ℝ => ((1, q.1, q.2) : ℝ × ℂ × ℝ)) (z₀, 0) := by fun_prop
    filter_upwards [hc2.eventually (h.open_source.mem_nhds h1)] with q hq
    have h5 := h.left_inv hq
    rw [h2] at h5
    have h6 : m (1, q.1, q.2) = Φ q.2 (e q.1) := by simp [m]
    rw [h6] at h5
    rw [h5]; exact ⟨rfl, rfl⟩

/-- the signed crossing time near a point of the section -/
private theorem sig (S : Sec H Q Φ e) (z₀ : ℂ) : ∃ σ : V 1 → ℝ, (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ σ y) ∧ σ (e z₀) = 0 ∧
    ∃ δ > 0, ∀ᶠ y in 𝓝 (e z₀), H y = 1 → ∀ s, |s| < δ → (Φ s y ∈ range e ↔ σ y + s = 0) ∧ σ (Φ s y) = σ y + s := by
  obtain ⟨ζ, σ, hζ, hσ, ζ0, σ0, h1, h2⟩ := S.loc z₀
  -- points of the section near `e z₀` have parameters near `z₀`
  have h3 : ∀ᶠ y in 𝓝 (e z₀), y ∈ range e → σ y = 0 := by
    have : ∀ᶠ z in 𝓝 z₀, σ (e z) = 0 := by
      have hc : ContinuousAt (fun z : ℂ => ((z, 0) : ℂ × ℝ)) z₀ := by fun_prop
      filter_upwards [hc.eventually h2] with z hz
      simpa [S.zero] using hz.1
    obtain ⟨N, hN, h⟩ := S.emb z₀ _ this
    filter_upwards [hN] with y hy
    rintro ⟨z, rfl⟩
    exact h z hy
  have cΦ : ContinuousAt (fun q : ℝ × V 1 => Φ q.1 q.2) (0, e z₀) := S.sm.continuous.continuousAt
  have h3' : ∀ᶠ q : ℝ × V 1 in 𝓝 (0, e z₀), Φ q.1 q.2 ∈ range e → σ (Φ q.1 q.2) = 0 := by
    have h5 : ∀ᶠ y in 𝓝 (Φ 0 (e z₀)), y ∈ range e → σ y = 0 := by rw [S.zero]; exact h3
    exact cΦ.eventually h5
  have h4 : ∀ᶠ q : ℝ × V 1 in 𝓝 (0, e z₀), σ (Φ (σ q.2 + q.1) (e (ζ q.2))) = σ q.2 + q.1 := by
    have hc : ContinuousAt (fun q : ℝ × V 1 => ((ζ q.2, σ q.2 + q.1) : ℂ × ℝ)) (0, e z₀) := by
      have a1 : ContinuousAt (fun q : ℝ × V 1 => ζ q.2) (0, e z₀) := ContinuousAt.comp (f := Prod.snd) (g := ζ) hζ.self_of_nhds.continuousAt continuousAt_snd
      have a2 : ContinuousAt (fun q : ℝ × V 1 => σ q.2) (0, e z₀) := ContinuousAt.comp (f := Prod.snd) (g := σ) hσ.self_of_nhds.continuousAt continuousAt_snd
      exact a1.prodMk (a2.add continuousAt_fst)
    have : ∀ᶠ p : ℂ × ℝ in 𝓝 (ζ (e z₀), σ (e z₀) + 0), σ (Φ p.2 (e p.1)) = p.2 := by
      rw [ζ0, σ0, add_zero]; exact h2.mono fun q hq => hq.1
    exact hc.eventually this
  obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 (h3'.and h4)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨σ, hσ, σ0, δ, hδ, ?_⟩
  filter_upwards [h1, hN] with y hy1 hy2 hyS s hs
  have hsU : s ∈ U := hδU (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
  obtain ⟨a1, a2⟩ := hUN (mk_mem_prod hsU hy2)
  have e1 : Φ s y = Φ (σ y + s) (e (ζ y)) := by
    conv_lhs => rw [← hy1 hyS]
    rw [S.grp, add_comm]
  have e2 : σ (Φ s y) = σ y + s := by rw [e1]; exact a2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, e2⟩
  · rw [← e2]; exact a1 h
  · rw [e1, h, S.zero]; exact mem_range_self _

/-- the set of hitting times is closed -/
private theorem closed_hits (S : Sec H Q Φ e) {y : V 1} (hy : H y = 1) (hq : y ∉ Q) : IsClosed {s : ℝ | Φ s y ∈ range e} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨N, hN, h⟩ := S.cl (Φ s y) (by rw [S.lev, hy]) (S.inv _ _ hq) hs
  have hc : ContinuousAt (fun s => Φ s y) s := (S.der s y hy).continuousAt
  filter_upwards [hc hN] with u hu
  rintro ⟨z, hz⟩
  exact h z (by rw [hz]; exact hu)

/-- `T` is the first positive time at which the trajectory of `y` in the direction `o = ± 1` meets the section -/
private def First (Φ : ℝ → V 1 → V 1) (e : ℂ → V 1) (o : ℝ) (y : V 1) (T : ℝ) : Prop :=
  0 < T ∧ Φ (o * T) y ∈ range e ∧ ∀ s, 0 < s → s < T → Φ (o * s) y ∉ range e

private theorem First.unique {o T T' : ℝ} {y : V 1} (h : First Φ e o y T) (h' : First Φ e o y T') : T = T' := by
  rcases lt_trichotomy T T' with h1 | h1 | h1
  · exact absurd h.2.1 (h'.2.2 _ h.1 h1)
  · exact h1
  · exact absurd h'.2.1 (h.2.2 _ h'.1 h1)

private theorem first_exists (S : Sec H Q Φ e) {o : ℝ} (ho : o = 1 ∨ o = -1) {y : V 1} (hy : H y = 1) (hq : y ∉ Q) : ∃ T, First Φ e o y T := by
  have oo : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  have oa : |o| = 1 := by rcases ho with rfl | rfl <;> simp
  let A : Set ℝ := {s | Φ (o * s) y ∈ range e}
  have hA : IsClosed A := (S.closed_hits hy hq).preimage (continuous_const.mul continuous_id)
  obtain ⟨s₁, hs₁, h1⟩ : ∃ s > 0, s ∈ A := by
    rcases ho with rfl | rfl
    · obtain ⟨s, h1, h2⟩ := S.fwd y hy hq; exact ⟨s, h1, by simpa [A] using h2⟩
    · obtain ⟨s, h1, h2⟩ := S.bwd y hy hq; exact ⟨-s, by linarith, by simpa [A] using h2⟩
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ s, 0 < s → s < δ → s ∉ A := by
    by_cases h : y ∈ range e
    · obtain ⟨z₀, rfl⟩ := h
      obtain ⟨σ, -, σ0, δ, hδ, h⟩ := S.sig z₀
      refine ⟨δ, hδ, fun s h0 h1 h2 => ?_⟩
      have := ((h.self_of_nhds (S.mem _) (o * s) (by rw [abs_mul, oa, one_mul, abs_of_pos h0]; exact h1)).1).1 h2
      rw [σ0, zero_add] at this
      have : o * (o * s) = 0 := by rw [this, mul_zero]
      rw [← mul_assoc, oo, one_mul] at this
      linarith
    · have : (0 : ℝ) ∈ Aᶜ := by simpa [A, S.zero] using h
      obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hA.isOpen_compl 0 this
      exact ⟨δ, hδ, fun s h0 h1 => h2 (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos h0]; exact h1)⟩
  have hs₁δ : δ ≤ s₁ := not_lt.1 fun h => hd s₁ hs₁ h h1
  obtain ⟨T, hT, hmin⟩ := (isCompact_Icc.inter_right hA : IsCompact (Icc δ s₁ ∩ A)).exists_isLeast ⟨s₁, ⟨hs₁δ, le_rfl⟩, h1⟩
  refine ⟨T, hδ.trans_le hT.1.1, hT.2, fun s h0 h2 h3 => ?_⟩
  rcases lt_or_ge s δ with h4 | h4
  · exact hd s h0 h4 h3
  · exact absurd (hmin ⟨⟨h4, h2.le.trans hT.1.2⟩, h3⟩) (not_le.2 h2)

/-- the first hitting time depends smoothly on the starting point, off the section -/
private theorem first_smooth (S : Sec H Q Φ e) {o : ℝ} (ho : o = 1 ∨ o = -1) {y₀ : V 1} (hy : H y₀ = 1) (hq : y₀ ∉ Q) (hn : y₀ ∉ range e) {T : ℝ}
    (hT : First Φ e o y₀ T) : ∃ τ : V 1 → ℝ, (∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) ∧ ∀ᶠ y in 𝓝 y₀, H y = 1 → First Φ e o y (τ y) := by
  have oo : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  have oa : |o| = 1 := by rcases ho with rfl | rfl <;> simp
  obtain ⟨T0, ⟨z₁, hz₁⟩, hT2⟩ := hT
  obtain ⟨σ, hσ, σ0, δ, hδ, h⟩ := S.sig z₁
  have hcT : ContinuousAt (Φ (o * T)) y₀ := (S.sm.continuous.comp (by fun_prop : Continuous fun y : V 1 => (o * T, y))).continuousAt
  let τ : V 1 → ℝ := fun y => T - o * σ (Φ (o * T) y)
  have hτ : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y := by
    have h2 : ∀ᶠ y in 𝓝 (Φ (o * T) y₀), ContDiffAt ℝ ∞ σ y := by rw [← hz₁]; exact hσ
    filter_upwards [hcT.eventually h2] with y hy
    have h1 : ContDiffAt ℝ ∞ (Φ (o * T)) y := (S.sm.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    exact contDiffAt_const.sub (contDiffAt_const.mul (hy.comp y h1))
  have τ0 : τ y₀ = T := by simp only [τ]; rw [← hz₁, σ0, mul_zero, sub_zero]
  refine ⟨τ, hτ, ?_⟩
  set d := min (δ / 2) (T / 2) with hdd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ δ / 2 := min_le_left _ _
  have hd2 : d ≤ T / 2 := min_le_right _ _
  -- no hits before `T - d`
  have e1 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ Icc 0 (T - d), Φ (o * s) y ∉ range e := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hns : Φ (o * s) y₀ ∉ range e := by
      rcases hs.1.lt_or_eq with h0 | h0
      · exact hT2 s h0 (by linarith [hs.2])
      · rw [← h0, mul_zero, S.zero]; exact hn
    obtain ⟨N, hN, h3⟩ := S.cl _ (by rw [S.lev, hy]) (S.inv (o * s) _ hq) hns
    have hc : ContinuousAt (fun q : V 1 × ℝ => Φ (o * q.2) q.1) (y₀, s) :=
      (S.sm.continuous.comp (by fun_prop : Continuous fun q : V 1 × ℝ => (o * q.2, q.1))).continuousAt
    filter_upwards [hc hN] with q hq
    rintro ⟨z, hz⟩
    exact h3 z (by rw [hz]; exact hq)
  have e2 : ∀ᶠ y in 𝓝 y₀, H (Φ (o * T) y) = 1 → ∀ s, |s| < δ → (Φ s (Φ (o * T) y) ∈ range e ↔ σ (Φ (o * T) y) + s = 0) ∧
      σ (Φ s (Φ (o * T) y)) = σ (Φ (o * T) y) + s := by
    have h5 : ∀ᶠ y in 𝓝 (Φ (o * T) y₀), H y = 1 → ∀ s, |s| < δ → (Φ s y ∈ range e ↔ σ y + s = 0) ∧ σ (Φ s y) = σ y + s := by
      rw [← hz₁]; exact h
    exact hcT.eventually h5
  have e3 : ∀ᶠ y in 𝓝 y₀, |τ y - T| < d := by
    have : ∀ᶠ u in 𝓝 (τ y₀), |u - T| < d := by
      rw [τ0]
      filter_upwards [Metric.ball_mem_nhds T hd0] with u hu
      rwa [mem_ball, Real.dist_eq] at hu
    exact hτ.self_of_nhds.continuousAt.eventually this
  filter_upwards [e1, e2, e3] with y h1 h2 h3 hyS
  have h2' := h2 (by rw [S.lev, hyS])
  have h4 := abs_lt.1 h3
  have key : ∀ s, |s - T| < δ → (Φ (o * s) y ∈ range e ↔ s = τ y) := fun s hs => by
    have := (h2' (o * (s - T)) (by rw [abs_mul, oa, one_mul]; exact hs)).1
    rw [S.grp, show o * (s - T) + o * T = o * s by ring] at this
    rw [this]
    simp only [τ]
    constructor
    · intro h
      have h5 : o * (σ (Φ (o * T) y) + o * (s - T)) = 0 := by rw [h, mul_zero]
      linear_combination h5 - (s - T) * oo
    · intro h
      have h6 : s - T = -(o * σ (Φ (o * T) y)) := by linarith
      rw [h6]; linear_combination -(σ (Φ (o * T) y)) * oo
  refine ⟨by linarith, (key _ (by linarith)).2 rfl, fun s h5 h6 h7 => ?_⟩
  rcases le_or_gt s (T - d) with h8 | h8
  · exact h1 s ⟨h5.le, h8⟩ h7
  · have := (key s (by rw [abs_lt]; constructor <;> linarith)).1 h7
    linarith

end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- `exp (2π i x)` -/
private noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

private theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem cis_one : cis 1 = 1 := by simp only [cis, mul_one]; push_cast; exact Complex.exp_two_pi_mul_I

private theorem cis_zero : cis 0 = 1 := by simp [cis]

private theorem cis_eq_one {x : ℝ} : cis x = 1 ↔ ∃ n : ℤ, x = n := by
  simp only [cis]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [h]; push_cast; ring
    have h3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    have := Real.pi_pos
    nlinarith
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

namespace Sec
variable {H : V 1 → ℝ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1}
private theorem first_flow (S : Sec H Q Φ e) {y : V 1} (hn : y ∉ range e) {a b : ℝ} (ha : First Φ e (-1) y a) (hb : First Φ e 1 y b)
    {s : ℝ} (h1 : -a < s) (h2 : s < b) : First Φ e (-1) (Φ s y) (a + s) ∧ First Φ e 1 (Φ s y) (b - s) := by
  have key : ∀ u, -a < u → u < b → Φ u y ∉ range e := fun u h3 h4 => by
    rcases lt_trichotomy u 0 with h | h | h
    · have := ha.2.2 (-u) (by linarith) (by linarith); rwa [neg_mul_neg, one_mul] at this
    · rw [h, S.zero]; exact hn
    · have := hb.2.2 u h h4; rwa [one_mul] at this
  refine ⟨⟨by linarith, ?_, fun u h3 h4 => ?_⟩, ⟨by linarith, ?_, fun u h3 h4 => ?_⟩⟩
  · rw [S.grp, show -1 * (a + s) + s = -1 * a by ring]; exact ha.2.1
  · rw [S.grp]; exact key _ (by linarith) (by linarith)
  · rw [S.grp, show 1 * (b - s) + s = 1 * b by ring]; exact hb.2.1
  · rw [S.grp]; exact key _ (by linarith) (by linarith)

/-- The phase function of the section: smooth, increasing along the flow, equal to `1` exactly on the section. -/
private theorem exists_phase (S : Sec H Q Φ e) : ∃ F : V 1 → ℂ,
    (∀ y, H y = 1 → y ∉ Q → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧ (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = cis (g y')) ∧
      ∃ d > 0, HasDerivAt (fun s => g (Φ s y)) d 0) ∧
    (∀ y, H y = 1 → y ∉ Q → (F y = 1 ↔ y ∈ range e)) ∧
    ∀ y, H y = 1 → y ∉ Q → y ∉ range e → ∀ a b, First Φ e (-1) y a → First Φ e 1 y b → F y = cis (obκ (a, b)) := by
  classical
  let τ : ℝ → V 1 → ℝ := fun o y => if h : ∃ T, First Φ e o y T then h.choose else 0
  have hτ : ∀ o y T, First Φ e o y T → τ o y = T := fun o y T h => by
    have h1 : ∃ T, First Φ e o y T := ⟨T, h⟩
    simp only [τ, dif_pos h1]
    exact h1.choose_spec.unique h
  let F : V 1 → ℂ := fun y => if y ∈ range e then 1 else cis (obκ (τ (-1) y, τ 1 y))
  have F3 : ∀ y, H y = 1 → y ∉ Q → y ∉ range e → ∀ a b, First Φ e (-1) y a → First Φ e 1 y b → F y = cis (obκ (a, b)) := by
    intro y _ _ hn a b ha hb
    simp only [F, if_neg hn, hτ _ _ _ ha, hτ _ _ _ hb]
  refine ⟨F, fun y₀ hy hq => ?_, fun y hy hq => ⟨fun h => ?_, fun h => if_pos h⟩, F3⟩
  · by_cases hn : y₀ ∈ range e
    · obtain ⟨z₀, rfl⟩ := hn
      obtain ⟨σ, hσ, σ0, δ, hδ, h⟩ := S.sig z₀
      refine ⟨fun y => obk (σ y), hσ.mono fun y hy => obk_smooth.contDiffAt.comp _ hy, ?_, ?_⟩
      · have hsm : ∀ᶠ y in 𝓝 (e z₀), |σ y| < δ / 3 := by
          have : ∀ᶠ u in 𝓝 (σ (e z₀)), |u| < δ / 3 := by
            rw [σ0]
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 3)] with u hu
            rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hu
          exact hσ.self_of_nhds.continuousAt.eventually this
        have hQ : ∀ᶠ y in 𝓝 (e z₀), H y = 1 → y ∉ Q := by
          filter_upwards [h, hsm] with y h1 h2 hyS hyQ
          have h3 := ((h1 hyS (-σ y) (by rw [abs_neg]; linarith)).1).2 (by ring)
          obtain ⟨z, hz⟩ := h3
          have := S.inv (σ y) (e z) (S.nQ z)
          rw [hz, S.grp, add_neg_cancel, S.zero] at this
          exact this hyQ
        filter_upwards [h, hsm, hQ] with y h1 h2 h3 hyS
        have h1' := h1 hyS
        have h3' := h3 hyS
        have h2a := abs_lt.1 h2
        have h0 := (h1' 0 (by rw [abs_zero]; exact hδ)).1
        rw [S.zero, add_zero] at h0
        rcases lt_trichotomy (σ y) 0 with hs | hs | hs
        · have hn : y ∉ range e := fun h => hs.ne (h0.1 h)
          obtain ⟨a, ha⟩ := S.first_exists (Or.inr rfl) hyS h3'
          have hb : First Φ e 1 y (-σ y) := by
            refine ⟨by linarith, ?_, fun s h4 h5 h6 => ?_⟩
            · rw [one_mul]; exact ((h1' _ (by rw [abs_neg]; linarith)).1).2 (by ring)
            · rw [one_mul] at h6
              have := ((h1' s (by rw [abs_of_pos h4]; linarith)).1).1 h6
              linarith
          have haδ : δ ≤ a := by
            by_contra hcon
            have h4 := ha.2.1
            rw [neg_one_mul] at h4
            have := ((h1' (-a) (by rw [abs_neg, abs_of_pos ha.1]; linarith)).1).1 h4
            linarith [ha.1]
          rw [F3 y hyS h3' hn a _ ha hb, obκ_right (by linarith) (by linarith), obk_neg, sub_neg_eq_add, cis_add, cis_one, one_mul]
        · rw [hs, obk_zero, cis_zero]; exact if_pos (h0.2 hs)
        · have hn : y ∉ range e := fun h => hs.ne' (h0.1 h)
          obtain ⟨b, hb⟩ := S.first_exists (Or.inl rfl) hyS h3'
          have ha : First Φ e (-1) y (σ y) := by
            refine ⟨hs, ?_, fun s h4 h5 h6 => ?_⟩
            · rw [neg_one_mul]; exact ((h1' _ (by rw [abs_neg]; linarith)).1).2 (by ring)
            · rw [neg_one_mul] at h6
              have := ((h1' (-s) (by rw [abs_neg, abs_of_pos h4]; linarith)).1).1 h6
              linarith
          have hbδ : δ ≤ b := by
            by_contra hcon
            have h4 := hb.2.1
            rw [one_mul] at h4
            have := ((h1' b (by rw [abs_of_pos hb.1]; linarith)).1).1 h4
            linarith [hb.1]
          rw [F3 y hyS h3' hn _ b ha hb, obκ_left (by linarith) (by linarith)]
      · refine ⟨deriv obk 0, obk_deriv 0, ?_⟩
        have h1 : (fun s => obk (σ (Φ s (e z₀)))) =ᶠ[𝓝 0] obk := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
          rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
          rw [((h.self_of_nhds) (S.mem _) s hs).2, σ0, zero_add]
        exact ((obk_smooth.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq h1
    · obtain ⟨a, ha⟩ := S.first_exists (Or.inr rfl) hy hq
      obtain ⟨b, hb⟩ := S.first_exists (Or.inl rfl) hy hq
      obtain ⟨α, hα, hα2⟩ := S.first_smooth (Or.inr rfl) hy hq hn ha
      obtain ⟨β, hβ, hβ2⟩ := S.first_smooth (Or.inl rfl) hy hq hn hb
      have α0 : α y₀ = a := (hα2.self_of_nhds hy).unique ha
      have β0 : β y₀ = b := (hβ2.self_of_nhds hy).unique hb
      refine ⟨fun y => obκ (α y, β y), ?_, ?_, ?_⟩
      · have hpos : ∀ᶠ y in 𝓝 y₀, 0 < α y + β y := (hα.self_of_nhds.continuousAt.add hβ.self_of_nhds.continuousAt).eventually
          (lt_mem_nhds (by change 0 < α y₀ + β y₀; rw [α0, β0]; linarith [ha.1, hb.1]))
        filter_upwards [hα, hβ, hpos] with y h1 h2 h3
        exact ContDiffAt.comp y (g := obκ) (f := fun y => (α y, β y)) (obκ_smooth h3) (h1.prodMk h2)
      · obtain ⟨N, hN, hN2⟩ := S.cl _ hy hq hn
        filter_upwards [hα2, hβ2, hN] with y h1 h2 h3 hyS
        have hn' : y ∉ range e := by rintro ⟨z, hz⟩; exact hN2 z (by rw [hz]; exact h3)
        simp only [F, if_neg hn', hτ _ _ _ (h1 hyS), hτ _ _ _ (h2 hyS)]
      · have hc : ContinuousAt (fun s => Φ s y₀) 0 := (S.der 0 y₀ hy).continuousAt
        have hc' : Tendsto (fun s => Φ s y₀) (𝓝 0) (𝓝 y₀) := by
          have := hc.tendsto; rwa [S.zero] at this
        have h1 : (fun s => obκ (α (Φ s y₀), β (Φ s y₀))) =ᶠ[𝓝 0] fun s => obκ (a + s, b - s) := by
          filter_upwards [hc'.eventually hα2, hc'.eventually hβ2, Ioo_mem_nhds (neg_neg_of_pos ha.1) hb.1] with s h1 h2 h3
          have h4 := S.first_flow hn ha hb h3.1 h3.2
          rw [(h1 (by rw [S.lev, hy])).unique h4.1, (h2 (by rw [S.lev, hy])).unique h4.2]
        have d1 : HasDerivAt (fun s : ℝ => a + s) 1 0 := (hasDerivAt_id' _).const_add _
        have d2 : HasDerivAt (fun s : ℝ => b - s) (-1) 0 := (hasDerivAt_id' _).const_sub _
        have h2 := obκ_deriv d1 d2 one_pos (by norm_num) (by simpa using ha.1.le) (by simpa using hb.1.le) (by simpa using by linarith [ha.1, hb.1])
        refine ⟨_, h2, HasDerivAt.congr_of_eventuallyEq ?_ h1⟩
        refine DifferentiableAt.hasDerivAt ?_
        by_contra hcon
        rw [deriv_zero_of_not_differentiableAt hcon] at h2
        exact lt_irrefl _ h2
  · by_contra hn
    obtain ⟨a, ha⟩ := S.first_exists (Or.inr rfl) hy hq
    obtain ⟨b, hb⟩ := S.first_exists (Or.inl rfl) hy hq
    rw [F3 y hy hq hn a b ha hb] at h
    obtain ⟨n, h1⟩ := cis_eq_one.1 h
    have h2 := obκ_mem ha.1 hb.1
    rw [h1] at h2
    have h3 : (0 : ℤ) < n := by exact_mod_cast h2.1
    have h4 : n < (1 : ℤ) := by exact_mod_cast h2.2
    omega

end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem ob_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p v : E}
    (hf : DifferentiableAt ℝ f p) {γ : ℝ → E} {a : ℝ} (hγ : HasDerivAt γ v a) (h0 : γ a = p) : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f p v) a := by
  subst h0; exact HasFDerivAt.comp_hasDerivAt a hf.hasFDerivAt hγ

variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1}
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the global Reeb flow -/
private structure RF (H : V 1 → ℝ) (Φ : ℝ → V 1 → V 1) : Prop where
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Φ p.1 p.2)
  zero : ∀ x, Φ 0 x = x
  grp : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  lev : ∀ t x, H (Φ t x) = H x
  der : ∀ t, ∀ x, H x = 1 → HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t
  inv : ∀ t, ∀ x, H x = 1 → fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x)

private theorem RF.total {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (R : RF H Φ) (t : ℝ) {x : V 1} (hx : H x = 1) (s : ℝ) (v : V 1) :
    fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x) (s, v) = s • reeb H (Φ t x) + fderiv ℝ (Φ t) x v := by
  have d := R.sm.differentiable (by simp) (t, x)
  have e1 := (ob_curve d ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl).unique (R.der t x hx)
  have e2 : fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x) (0, v) = fderiv ℝ (Φ t) x v := by
    have h1 : HasFDerivAt (Φ t) ((fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (V 1))) x :=
      HasFDerivAt.comp x (f := fun y : V 1 => ((t, y) : ℝ × V 1)) d.hasFDerivAt ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    rw [h1.fderiv]; rfl
  have : ((s, v) : ℝ × V 1) = s • ((1 : ℝ), (0 : V 1)) + ((0 : ℝ), v) := by simp
  rw [this, map_add, map_smul, e1, e2]

/-- local trajectories are given by the flow -/
private theorem RF.uniq {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (R : RF H Φ) {y : ℝ → V 1} {M : ℝ} (hy : ∀ s, |s| < M → H (y s) = 1 ∧ HasDerivAt y (reeb H (y s)) s)
    {s : ℝ} (hs : |s| < M) : y s = Φ s (y 0) := by
  have hd : ∀ s, |s| < M → HasDerivAt (fun s => Φ (-s) (y s)) 0 s := fun s hs => by
    have h1 := ob_curve (R.sm.differentiable (by simp) (-s, y s)) ((hasDerivAt_neg s).prodMk (hy s hs).2) rfl
    rw [R.total _ (hy s hs).1, R.inv _ _ (hy s hs).1, neg_one_smul, neg_add_cancel] at h1
    exact h1
  have hm : ∀ s, s ∈ Ioo (-M) M ↔ |s| < M := fun s => abs_lt.symm
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun s hs => (hd s ((hm s).1 hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s ((hm s).1 hs)).deriv) ((hm s).2 hs) ((hm 0).2 (by rw [abs_zero]; exact (abs_nonneg s).trans_lt hs))
  simp only [neg_zero, R.zero] at h2
  rw [← h2, R.grp, add_neg_cancel, R.zero]

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
section cut
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
end cut
/-- proper injective maps -/
private theorem ob_proper {Q : Set (V 1)} (hQ : IsClosed Q) {e : ℂ → V 1} (he : Continuous e) (hi : Function.Injective e) (nQ : ∀ z, e z ∉ Q)
    (hp : ∀ K, IsCompact K → Disjoint K Q → Bornology.IsBounded (e ⁻¹' K)) :
    (∀ z₀, ∀ W ∈ 𝓝 z₀, ∃ N ∈ 𝓝 (e z₀), ∀ z, e z ∈ N → z ∈ W) ∧ ∀ y, y ∉ Q → y ∉ range e → ∃ N ∈ 𝓝 y, ∀ z, e z ∉ N := by
  have key : ∀ y ∉ Q, ∃ N ∈ 𝓝 y, ∃ K : Set ℂ, IsCompact K ∧ ∀ z, e z ∈ N → z ∈ K := fun y hy => by
    obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hQ.isOpen_compl.mem_nhds hy)
    have h2 := hp _ (isCompact_closedBall y r) (disjoint_left.2 fun z hz => h1 hz)
    exact ⟨_, closedBall_mem_nhds y hr, _, h2.isCompact_closure, fun z hz => subset_closure hz⟩
  constructor
  · intro z₀ W hW
    obtain ⟨N, hN, K, hK, h1⟩ := key _ (nQ z₀)
    obtain ⟨W', hW', oW, zW⟩ := _root_.mem_nhds_iff.1 hW
    have h2 : IsClosed (e '' (K \ W')) := ((hK.diff oW).image he).isClosed
    refine ⟨N ∩ (e '' (K \ W'))ᶜ, inter_mem hN (h2.isOpen_compl.mem_nhds ?_), fun z hz => ?_⟩
    · rintro ⟨z, hz, he⟩; exact hz.2 (hi he ▸ zW)
    · by_contra hzW
      exact hz.2 ⟨z, ⟨h1 z hz.1, fun h => hzW (hW' h)⟩, rfl⟩
  · intro y hy hr
    obtain ⟨N, hN, K, hK, h1⟩ := key _ hy
    refine ⟨N ∩ (e '' K)ᶜ, inter_mem hN ((hK.image he).isClosed.isOpen_compl.mem_nhds ?_), fun z hz => hz.2 ⟨z, h1 z hz.1, rfl⟩⟩
    rintro ⟨z, -, hz⟩; exact hr ⟨z, hz⟩

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the flow preserves the complement of a periodic orbit -/
private theorem ob_Qinv {H : V 1 → ℝ} {P : ReebOrbit H} {Φ : ℝ → V 1 → V 1} (RR : RF H Φ) : ∀ s y, y ∉ range P.x → Φ s y ∉ range P.x := by
  rintro s y hy ⟨τ, hτ⟩
  apply hy
  have h1 := RR.uniq (y := fun s => P.x (τ + s)) (M := |(-s)| + 1) (fun s _ => ⟨P.mem _, by
    have := (P.hasDerivAt (τ + s)).comp_const_add τ s
    exact this⟩) (s := -s) (by linarith)
  simp only [add_zero] at h1
  rw [hτ, RR.grp, neg_add_cancel, RR.zero] at h1
  exact ⟨_, h1⟩

private theorem ob_flowRF {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) : ∃ Φ, RF H Φ := by
  obtain ⟨Φ, r1, r2, r3, r4, r5, r6⟩ := exists_reebFlow H hH
  exact ⟨Φ, r1, r2, r3, r4, r5, fun t x hx => (r6 t x hx).1, fun t x hx => (r6 t x hx).2.1⟩

private theorem ob_traj {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (RR : RF H Φ) {y : ℝ → V 1} (hy : IsReebTrajectory H y) (s : ℝ) : y s = Φ s (y 0) :=
  RR.uniq (M := |s| + 1) (fun s _ => ⟨hy.1 s, hy.2 s⟩) (by linarith)

/-- a global section by a plane -/
private def SB (H : V 1 → ℝ) (P : ReebOrbit H) (e : ℂ → V 1) : Prop :=
  ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
    (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
    (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
    ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e

private theorem SB.toSec {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {P : ReebOrbit H} {e : ℂ → V 1} (h : SB H P e) {Φ : ℝ → V 1 → V 1}
    (RR : RF H Φ) : Sec H (range P.x) Φ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : IsCompact (range P.x) := Function.Periodic.compact_of_continuous P.periodic P.T_pos.ne' (ReebOrbit.contDiff_x H hH P).continuous
  obtain ⟨emb, cl⟩ := ob_proper hc.isClosed h1.continuous h3 (fun z => (h2 z).2) h5
  have tr : ∀ y, H y = 1 → IsReebTrajectory H fun t => Φ t y := fun y hy => ⟨fun t => (RR.lev t y).trans hy, fun t => RR.der t y hy⟩
  refine ⟨hH, RR.sm, RR.zero, RR.grp, RR.dinj, RR.lev, RR.der, ob_Qinv RR, h1, fun z => (h2 z).1, fun z => (h2 z).2, h3, fun z v β hv => ?_,
    emb, fun y _ => cl y, fun y hy hq => (h6 _ (tr y hy) (by simp only [RR.zero]; exact hq)).1,
    fun y hy hq => (h6 _ (tr y hy) (by simp only [RR.zero]; exact hq)).2⟩
  have hβ : β = 0 := by
    by_contra hβ
    refine (h4 z).2 ⟨-(β⁻¹ • v), ?_⟩
    have : fderiv ℝ e z v = -(β • reeb H (e z)) := eq_neg_of_add_eq_zero_left hv
    rw [map_neg, map_smul, this, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  subst hβ
  rw [zero_smul, add_zero] at hv
  exact ⟨(h4 z).1 (hv.trans (map_zero _).symm), rfl⟩

private theorem exists_phase_function_of_global_section_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) :
    ∃ F : V 1 → ℂ,
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → ∀ a b : ℝ, 0 < a → 0 < b →
        y (-a) ∈ range e → y b ∈ range e → (∀ s, -a < s → s < b → y s ∉ range e) →
        F (y 0) = Complex.exp (((2 * Real.pi *
          (a / (2 * Real.sqrt (1 + a ^ 2)) * (1 - Real.smoothTransition (3 * a / (a + b) - 1)) +
            (1 - b / (2 * Real.sqrt (1 + b ^ 2))) * Real.smoothTransition (3 * a / (a + b) - 1)) : ℝ) : ℂ) *
          Complex.I) := by
  obtain ⟨Φ, RR⟩ := ob_flowRF hH
  have S := SB.toSec hH (P := P) ⟨he, hmem, hinj, himm, hprop, hret⟩ RR
  obtain ⟨F, F1, F2, F3⟩ := S.exists_phase
  refine ⟨F, fun y hy hyQ => ?_, F2, fun y hy h0 a b ha hb h1 h2 h3 => ?_⟩
  · obtain ⟨g, a1, a2, d, hd, a3⟩ := F1 y hy hyQ
    refine ⟨g, a1, a2, ?_⟩
    have a4 := RR.der 0 y hy
    rw [RR.zero] at a4
    have a5 := ob_curve (a1.self_of_nhds.differentiableAt (by simp)) a4 (RR.zero y)
    rw [a5.unique a3]; exact hd
  · have ht := ob_traj RR hy
    refine F3 (y 0) (hy.1 0) h0 (h3 0 (by linarith) hb) a b ⟨ha, by rw [neg_one_mul, ← ht]; exact h1, fun s s1 s2 => ?_⟩
      ⟨hb, by rw [one_mul, ← ht]; exact h2, fun s s1 s2 => ?_⟩
    · rw [neg_one_mul, ← ht]; exact h3 _ (by linarith) (by linarith)
    · rw [one_mul, ← ht]; exact h3 _ (by linarith) (by linarith)

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) :
    ∃ F : V 1 → ℂ,
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → ∀ a b : ℝ, 0 < a → 0 < b →
        y (-a) ∈ range e → y b ∈ range e → (∀ s, -a < s → s < b → y s ∉ range e) →
        F (y 0) = Complex.exp (((2 * Real.pi *
          (a / (2 * Real.sqrt (1 + a ^ 2)) * (1 - Real.smoothTransition (3 * a / (a + b) - 1)) +
            (1 - b / (2 * Real.sqrt (1 + b ^ 2))) * Real.smoothTransition (3 * a / (a + b) - 1)) : ℝ) : ℂ) *
          Complex.I) :=
  exists_phase_function_of_global_section_aux H hH P e he hmem hinj himm hprop hret

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `P` be a periodic Reeb orbit on a strictly star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴` and let
`e : ℂ → S \ x(ℝ)` be a properly embedded plane transverse to the Reeb field which every Reeb
trajectory off `P` meets at positive and at negative times. There is a circle-valued phase function
`F` on `S \ x(ℝ)`: it is locally `exp (2πi g)` with `g` smooth and increasing along the Reeb field,
and `F = 1` exactly on the plane. At a point off the plane whose last and next crossing times are
`-a` and `b`, its value is given by an explicit function of `(a, b)`. -/
theorem exists_phase_function_of_global_section (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) :
    ∃ F : V 1 → ℂ,
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → ∀ a b : ℝ, 0 < a → 0 < b →
        y (-a) ∈ range e → y b ∈ range e → (∀ s, -a < s → s < b → y s ∉ range e) →
        F (y 0) = Complex.exp (((2 * Real.pi *
          (a / (2 * Real.sqrt (1 + a ^ 2)) * (1 - Real.smoothTransition (3 * a / (a + b) - 1)) +
            (1 - b / (2 * Real.sqrt (1 + b ^ 2))) * Real.smoothTransition (3 * a / (a + b) - 1)) : ℝ) : ℂ) *
          Complex.I) := by
  first
  | exact _root_.solution H hH P e he hmem hinj himm hprop hret
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
