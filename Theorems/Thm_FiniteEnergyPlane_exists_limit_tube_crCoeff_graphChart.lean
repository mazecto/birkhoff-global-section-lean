import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Definitions.Def_FiniteEnergyPlane_Winding

section




/-! # Conjugated structure, cylinder coordinates and scaling -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

noncomputable section

namespace FRL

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

private lemma cyl_eq (w₀ : ℂ) (s t : ℝ) :
    cylEndAt w₀ s t = w₀ + Complex.exp (-(2 * π) * (s + t * Complex.I)) := by
  simp only [cylEndAt, cwLoop]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma norm_cyl_sub (w₀ : ℂ) (s t : ℝ) : ‖cylEndAt w₀ s t - w₀‖ = Real.exp (-(2 * π * s)) := by
  rw [cyl_eq, add_sub_cancel_left, Complex.norm_exp]
  congr 1
  simp

private lemma cyl_ne (w₀ : ℂ) (s t : ℝ) : cylEndAt w₀ s t ≠ w₀ := by
  rw [← sub_ne_zero, ← norm_pos_iff, norm_cyl_sub]; exact Real.exp_pos _

/-- `(s, t) ↦ s + i t`. -/
private def stC : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma stC_apply (p : ℝ × ℝ) : stC p = p.1 + p.2 * Complex.I := by
  simp [stC, mul_comm]

private lemma hasFDerivAt_cyl (w₀ : ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2)
      (((cylEndAt w₀ p.1 p.2 - w₀) * (-(2 * π))) • stC) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (-(2 * π) : ℂ) * stC p) ((-(2 * π) : ℂ) • stC) p :=
    (stC.hasFDerivAt).const_mul _
  have h2 := h1.cexp.const_add w₀
  have e : (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) =
      fun p => w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := by
    ext p; rw [cyl_eq, stC_apply]
  have e' : cylEndAt w₀ p.1 p.2 = w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := congrFun e p
  rw [e]
  refine h2.congr_fderiv ?_
  rw [smul_smul, e', add_sub_cancel_left]

private lemma frm_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma frm_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  rw [hu t ⟨ht, hHt⟩, hu (scaleToS H y) (frm_scale_spec H hH y hy)]

/-- On `S`, `scaleToS = 1` and `proj = id`. -/
private lemma frm_scale_one {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : scaleToS H x = 1 ∧ proj H x = x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have h1 : scaleToS H x = 1 := frm_scale_unique H hH x hx0 1 one_pos (by simpa using hx)
  exact ⟨h1, by simp [proj, h1]⟩

end FRL

end

end FiniteEnergyPlane

/-! # `C^∞` convergence along the end of a half cylinder -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRL
open JHolomorphic

section gen
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma nle (m : ℕ) : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

private lemma iter_sub {f g : X → Y} {O : Set X} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) {x : X} (hx : x ∈ O) :
    iteratedFDeriv ℝ m (fun x => f x - g x) x = iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m g x := by
  have h1 := (hf.contDiffAt (hO.mem_nhds hx)).of_le (nle m)
  have h2 := (hg.contDiffAt (hO.mem_nhds hx)).of_le (nle m)
  exact iteratedFDeriv_sub_apply h1 h2

private lemma loc_iff {f : ℕ → X → Y} {g : X → Y} {O : Set X} (hO : IsOpen O) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O)
    (hg : ContDiffOn ℝ ∞ g O) : TendstoCInftyLocOn f g O ↔ ∀ K ⊆ O, IsCompact K → ∀ m : ℕ, ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (fun x => f n x - g x) x‖ < ε := by
  unfold TendstoCInftyLocOn
  refine forall_congr' fun K => forall_congr' fun hK => forall_congr' fun hKc => forall_congr' fun m => ?_
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  refine eventually_congr (Eventually.of_forall fun n => ?_)
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [iter_sub hO (hf n) hg m (hK hx), dist_comm, dist_eq_norm]

private lemma loc_congr {f f' : ℕ → X → Y} {g g' : X → Y} {O : Set X} (hO : IsOpen O)
    (h : TendstoCInftyLocOn f g O) (hf : ∀ n, EqOn (f' n) (f n) O) (hg : EqOn g' g O) :
    TendstoCInftyLocOn f' g' O := by
  intro K hK hKc m
  have ev : ∀ {a b : X → Y}, EqOn a b O → ∀ x ∈ O, iteratedFDeriv ℝ m a x = iteratedFDeriv ℝ m b x :=
    fun hab x hx => (Filter.EventuallyEq.iteratedFDeriv ℝ
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hx) hab) m).eq_of_nhds
  refine ((h K hK hKc m).congr (Eventually.of_forall fun n x hx => ?_)).congr_right fun x hx => ?_
  · exact (ev (hf n) x (hK hx)).symm
  · exact (ev hg x (hK hx)).symm

private lemma loc_const (f : X → Y) (O : Set X) : TendstoCInftyLocOn (fun _ => f) f O := by
  intro K _ _ m
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun e he => Eventually.of_forall fun _ _ _ => by simpa using he

private lemma loc_sub {f : ℕ → X → Y} {g : X → Y} {O : Set X} (hO : IsOpen O) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O)
    (hg : ContDiffOn ℝ ∞ g O) (h : TendstoCInftyLocOn f g O) :
    TendstoCInftyLocOn (fun n x => f n x - g x) (fun _ => 0) O := by
  rw [loc_iff hO (fun n => (hf n).sub hg) contDiffOn_const]
  simpa only [sub_zero] using (loc_iff hO hf hg).1 h

private lemma loc_fderiv {f : ℕ → X → Y} {g : X → Y} {O : Set X} (hO : IsOpen O) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O)
    (hg : ContDiffOn ℝ ∞ g O) (h : TendstoCInftyLocOn f g O) :
    TendstoCInftyLocOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) O := by
  have hd : ∀ {a : X → Y}, ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ (fderiv ℝ a) O := fun ha =>
    ha.fderiv_of_isOpen hO (by simp)
  rw [loc_iff hO (fun n => hd (hf n)) (hd hg)]
  intro K hK hKc m ε hε
  filter_upwards [(loc_iff hO hf hg).1 h K hK hKc (m + 1) ε hε] with n hn x hx
  have hxO := hK hx
  have e : (fun x => fderiv ℝ (f n) x - fderiv ℝ g x) =ᶠ[𝓝 x] fderiv ℝ fun x => f n x - g x := by
    filter_upwards [hO.mem_nhds hxO] with z hz
    exact (fderiv_fun_sub (((hf n).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      ((hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))).symm
  rw [(e.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_fderiv]
  exact hn x hx

private lemma loc_clm [FiniteDimensional ℝ Y] (L : Y →L[ℝ] Z) {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hO : IsOpen O) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O) (hg : ContDiffOn ℝ ∞ g O)
    (h : TendstoCInftyLocOn f g O) : TendstoCInftyLocOn (fun n x => L (f n x)) (fun x => L (g x)) O :=
  tendstoCInftyLocOn_comp hO isOpen_univ f g (fun _ => L) L hf hg (fun _ => L.contDiff.contDiffOn)
    L.contDiff.contDiffOn (fun _ _ _ => trivial) (fun _ _ => trivial) h (loc_const _ _)

private lemma loc_pt {f : ℕ → X → Y} {g : X → Y} {O : Set X} (h : TendstoCInftyLocOn f g O) {x : X}
    (hx : x ∈ O) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  have h1 := h {x} (singleton_subset_iff.2 hx) isCompact_singleton 0
  rw [Metric.tendstoUniformlyOn_iff] at h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h1 ε hε] with n hn
  have h2 := hn x rfl
  rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h2
  rw [dist_comm, dist_eq_norm]; exact h2

end gen

/-- From local convergence of all shifts to uniform convergence on the end. -/
private lemma zeroC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F) (s₀ : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi s₀ ×ˢ univ)) (hp : ∀ s t, f (s, t + 1) = f (s, t))
    (h : ∀ σ : ℕ → ℝ, (∀ n, s₀ + 1 ≤ σ n) → Tendsto σ atTop atTop →
      TendstoCInftyLocOn (fun n (p : ℝ × ℝ) => f (p.1 + σ n, p.2)) (fun _ => 0) (Ioo (-1) 1 ×ˢ univ)) :
    TendstoZeroCInfty f := by
  refine ⟨⟨s₀, hf⟩, fun m ε hε => ?_⟩
  by_contra hcon
  push_neg at hcon
  choose σ hσ t ht using fun n : ℕ => hcon (max (n : ℝ) (s₀ + 1))
  have hσt : Tendsto σ atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left _ _).trans (hσ n)) tendsto_natCast_atTop_atTop
  have h1 := h σ (fun n => (le_max_right _ _).trans (hσ n)) hσt ({0} ×ˢ Icc 0 1)
    (prod_mono (by simp) (subset_univ _)) (isCompact_singleton.prod isCompact_Icc) m
  rw [Metric.tendstoUniformlyOn_iff] at h1
  obtain ⟨n, hn⟩ := (h1 ε hε).exists
  have hper : ∀ (k : ℤ) (p : ℝ × ℝ), f (p + (0, (k : ℝ))) = f p := fun k p => by
    have h2 : Function.Periodic (fun t => f (p.1, t)) 1 := fun t => hp p.1 t
    have h3 := h2.int_mul k p.2
    simp only [mul_one] at h3
    show f (p.1 + 0, p.2 + k) = _
    rw [add_zero]; exact h3
  have hj : iteratedFDeriv ℝ m f (σ n, t n) = iteratedFDeriv ℝ m f (σ n, Int.fract (t n)) := by
    have e : (fun p => f (p + (0, ((⌊t n⌋ : ℤ) : ℝ)))) = f := funext (hper _)
    have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m ((0 : ℝ), ((⌊t n⌋ : ℤ) : ℝ))
      (σ n, Int.fract (t n))
    rw [e] at h2
    rw [h2]
    congr 1
    refine Prod.ext (by simp) ?_
    show t n = Int.fract (t n) + ⌊t n⌋
    rw [Int.fract_add_floor]
  have h3 := hn (0, Int.fract (t n)) ⟨rfl, (Int.fract_nonneg _), (Int.fract_lt_one _).le⟩
  have h4 : iteratedFDeriv ℝ m (fun p : ℝ × ℝ => f (p.1 + σ n, p.2)) (0, Int.fract (t n)) =
      iteratedFDeriv ℝ m f (σ n, Int.fract (t n)) := by
    have e : (fun p : ℝ × ℝ => f (p.1 + σ n, p.2)) = fun p => f (p + (σ n, 0)) := by
      ext p; congr 1; exact Prod.ext rfl (by simp)
    rw [e, iteratedFDeriv_comp_add_right]
    congr 1; exact Prod.ext (by simp) (by simp)
  rw [h4, ← hj, iteratedFDeriv_zero_fun, dist_eq_norm] at h3
  have h5 := ht n
  simp only [Pi.zero_apply, zero_sub, norm_neg] at h3
  linarith

/-- Uniform convergence on the end gives local convergence of all shifts. -/
private lemma shiftC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : ℝ × ℝ × ℂ → F) (s₀ c : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi s₀ ×ˢ (univ ×ˢ ball 0 c)))
    (hg : ContDiffOn ℝ ∞ g (Ioi s₀ ×ˢ (univ ×ˢ ball 0 c)))
    (h : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => f q - g q) (s, t, b)‖ < ε)
    (σ : ℕ → ℝ) (hσ : ∀ n, s₀ + 1 ≤ σ n) (hσt : Tendsto σ atTop atTop) :
    TendstoCInftyLocOn (fun n (q : ℝ × ℝ × ℂ) => f (q.1 + σ n, q.2) - g (q.1 + σ n, q.2)) (fun _ => 0)
      (Ioo (-1) 1 ×ˢ (univ ×ˢ ball 0 c)) := by
  have hO : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ ×ˢ ball 0 c) : Set (ℝ × ℝ × ℂ)) :=
    isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball)
  have hs : ∀ n, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.1 + σ n, q.2) := fun n =>
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hm : ∀ n, MapsTo (fun q : ℝ × ℝ × ℂ => (q.1 + σ n, q.2)) (Ioo (-1) 1 ×ˢ (univ ×ˢ ball 0 c))
      (Ioi s₀ ×ˢ (univ ×ˢ ball 0 c)) := fun n q hq =>
    ⟨by have := hq.1.1; have := hσ n; show s₀ < q.1 + σ n; linarith, hq.2⟩
  refine (loc_iff hO (fun n => (hf.sub hg).comp (hs n).contDiffOn (hm n)) contDiffOn_const).2 ?_
  intro K hK hKc m ε hε
  obtain ⟨S, hS⟩ := h m ε hε
  filter_upwards [hσt.eventually_ge_atTop (S + 1)] with n hn q hq
  have hq' := hK hq
  have e : (fun q : ℝ × ℝ × ℂ => f (q.1 + σ n, q.2) - g (q.1 + σ n, q.2) - 0) =
      fun q => (fun q => f q - g q) (q + (σ n, 0)) := by
    ext q
    have : q + (σ n, 0) = (q.1 + σ n, q.2) := Prod.ext rfl (by simp)
    rw [this, sub_zero]
  refine (congrArg (fun F => ‖iteratedFDeriv ℝ m F q‖) e).trans_lt ?_
  show ‖iteratedFDeriv ℝ m (fun x => (fun q => f q - g q) (x + (σ n, 0))) q‖ < ε
  rw [iteratedFDeriv_comp_add_right (f := fun q => f q - g q) m (σ n, 0) q]
  have e2 : q + (σ n, 0) = (q.1 + σ n, q.2.1, q.2.2) := Prod.ext rfl (by simp)
  rw [e2]
  exact hS _ (by have := hq'.1.1; linarith) _ _ hq'.2.2

end FRL

end

end FiniteEnergyPlane

/-! # A graph chart in cylindrical coordinates at a puncture -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRL

private abbrev WW := ℝ × ℝ × ℂ
private abbrev RV := ℝ × V 1

/-- The derivative of `(a, x) ↦ e^{2a} x`, divided by `e^{2a}`. -/
private def th (x : V 1) : RV →L[ℝ] V 1 :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (V 1)).smulRight x + ContinuousLinearMap.snd ℝ ℝ (V 1)

private lemma th_apply (x : V 1) (p : RV) : th x p = (2 * p.1) • x + p.2 := rfl

/-- The structure `K` pulled back by `th x ∘ A`. -/
private def KK (K : V 1 → V 1 →L[ℝ] V 1) (p : V 1 × (WW →L[ℝ] RV)) : WW →L[ℝ] WW :=
  ((th p.1).comp p.2).inverse.comp ((K p.1).comp ((th p.1).comp p.2))

private lemma inv_of_bij {D : WW →L[ℝ] V 1} (h : Function.Bijective D) : D.IsInvertible :=
  ⟨(LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv, rfl⟩

private lemma KK_spec {K : V 1 → V 1 →L[ℝ] V 1} {x : V 1} {A : WW →L[ℝ] RV}
    (h : Function.Bijective ((th x).comp A)) (v : WW) :
    th x (A (KK K (x, A) v)) = K x (th x (A v)) := by
  exact congrArg (fun L : V 1 →L[ℝ] V 1 => L (K x (th x (A v)))) (inv_of_bij h).self_comp_inverse

private lemma contDiff_th : ContDiff ℝ ∞ th :=
  ((ContinuousLinearMap.smulRightL ℝ RV (V 1)
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (V 1))).contDiff).add contDiff_const

private lemma contDiff_thA : ContDiff ℝ ∞ fun p : V 1 × (WW →L[ℝ] RV) => (th p.1).comp p.2 :=
  (contDiff_th.comp contDiff_fst).clm_comp contDiff_snd

/-- The set where `KK` is smooth. -/
private def Good : Set (V 1 × (WW →L[ℝ] RV)) := {p | p.1 ≠ 0 ∧ ((th p.1).comp p.2).IsInvertible}

private lemma isOpen_Good : IsOpen Good := by
  refine (isOpen_ne.preimage continuous_fst).inter ?_
  have h : IsOpen {D : WW →L[ℝ] V 1 | D.IsInvertible} := by
    have := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := WW) (F := V 1)
    convert this using 1
    ext D; exact Iff.rfl
  exact h.preimage contDiff_thA.continuous

private lemma contDiffOn_KK {K : V 1 → V 1 →L[ℝ] V 1} (hK : ContDiffOn ℝ ∞ K {y | y ≠ 0}) :
    ContDiffOn ℝ ∞ (KK K) Good := by
  intro p hp
  have h1 : ContDiffAt ℝ ∞ (fun p : V 1 × (WW →L[ℝ] RV) => ((th p.1).comp p.2).inverse) p :=
    ContDiffAt.comp p (g := ContinuousLinearMap.inverse) hp.2.contDiffAt_map_inverse
      contDiff_thA.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : V 1 × (WW →L[ℝ] RV) => K p.1) p :=
    ContDiffAt.comp p (g := K) (hK.contDiffAt (isOpen_ne.mem_nhds hp.1)) contDiffAt_fst
  exact (h1.clm_comp (h2.clm_comp contDiff_thA.contDiffAt)).contDiffWithinAt

/-- The chart in cylindrical coordinates. -/
private def ka (w₀ : ℂ) (q : WW) : ℂ × ℂ := (cylEndAt w₀ q.1 q.2.1, q.2.2)

/-- The symplectization coordinates of the chart. -/
private def Gc (H : V 1 → ℝ) (Φ : ℂ × ℂ → V 1) (w₀ : ℂ) (q : WW) : RV := symplCoord H (Φ (ka w₀ q))

/-- The derivative of `ka`. -/
private def dk (w₀ : ℂ) (q : WW) : WW →L[ℝ] ℂ × ℂ := fderiv ℝ (ka w₀) q

private lemma contDiff_cylE (w₀ : ℂ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2 := by
  have e : (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) =
      fun p => w₀ + Complex.exp (-(2 * π) * (p.1 + p.2 * Complex.I)) := by
    ext p; exact cyl_eq w₀ p.1 p.2
  rw [e]
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_const.add ((contDiff_const.mul (h1.add (h2.mul contDiff_const))).cexp)

private lemma contDiff_ka (w₀ : ℂ) : ContDiff ℝ ∞ (ka w₀) :=
  ((contDiff_cylE w₀).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd)

private lemma dk_apply (w₀ : ℂ) (q v : WW) : dk w₀ q v =
    ((cylEndAt w₀ q.1 q.2.1 - w₀) * (-(2 * π)) * (v.1 + v.2.1 * Complex.I), v.2.2) := by
  have ha : HasFDerivAt (fun q : WW => (q.1, q.2.1)) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))) q :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))).hasFDerivAt
  have h1 : HasFDerivAt (fun q : WW => cylEndAt w₀ q.1 q.2.1) _ q :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) (f := fun q : WW => (q.1, q.2.1)) q
      (hasFDerivAt_cyl w₀ (q.1, q.2.1)) ha
  have h2 : HasFDerivAt (fun q : WW => q.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).hasFDerivAt
  have h3 : HasFDerivAt (ka w₀) _ q := h1.prodMk h2
  rw [dk, h3.fderiv]
  refine Prod.ext ?_ rfl
  show ((cylEndAt w₀ q.1 q.2.1 - w₀) * (-(2 * π))) • stC (v.1, v.2.1) = _
  rw [stC_apply, smul_eq_mul]

section chart
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J) {Φ : ℂ × ℂ → V 1} {w₀ : ℂ} {q : WW}
  (hs : ContDiffAt ℝ ∞ Φ (ka w₀ q)) (h0 : Φ (ka w₀ q) ≠ 0)
include hH hs h0

private lemma contDiffAt_Gc : ContDiffAt ℝ ∞ (Gc H Φ w₀) q := by
  have h1 := contDiffAt_aCoord_proj H hH _ h0
  have h2 : ContDiffAt ℝ ∞ (fun q => Φ (ka w₀ q)) q := hs.comp q (contDiff_ka w₀).contDiffAt
  exact (ContDiffAt.comp q h1.1 h2).prodMk (ContDiffAt.comp q h1.2 h2)

include hJ

private lemma chart_deriv (v : WW) : fderiv ℝ Φ (ka w₀ q) (dk w₀ q v) =
    Real.exp (2 * (Gc H Φ w₀ q).1) • th (Gc H Φ w₀ q).2 (fderiv ℝ (Gc H Φ w₀) q v) := by
  have hG := ((contDiffAt_Gc hH hs h0).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun q => Φ (ka w₀ q)) ((fderiv ℝ Φ (ka w₀ q)).comp (dk w₀ q)) q :=
    HasFDerivAt.comp q (hs.differentiableAt (by simp)).hasFDerivAt
      ((contDiff_ka w₀).differentiable (by simp) q).hasFDerivAt
  have ha : HasFDerivAt (fun q => (Gc H Φ w₀ q).1) _ q :=
    (ContinuousLinearMap.fst ℝ ℝ (V 1)).hasFDerivAt.comp q hG
  have hx : HasFDerivAt (fun q => (Gc H Φ w₀ q).2) _ q :=
    (ContinuousLinearMap.snd ℝ ℝ (V 1)).hasFDerivAt.comp q hG
  have h2 := ((ha.const_mul 2).exp).smul hx
  have e : (fun q => Φ (ka w₀ q)) =ᶠ[𝓝 q]
      fun q => Real.exp (2 * (Gc H Φ w₀ q).1) • (Gc H Φ w₀ q).2 := by
    have hc : ContinuousAt (fun q => Φ (ka w₀ q)) q := h1.continuousAt
    filter_upwards [hc.eventually_ne h0] with q hq
    exact ((jtilde_isAlmostComplexOn H hH J hJ).2.2.2.1 _ hq).2
  have h3 := congrArg (fun L : WW →L[ℝ] V 1 => L v) (h1.unique (h2.congr_of_eventuallyEq e))
  refine h3.trans ?_
  rw [th_apply]
  simp [smul_smul]
  module

variable (hb : Function.Bijective (fderiv ℝ Φ (ka w₀ q))) (hw : cylEndAt w₀ q.1 q.2.1 ≠ w₀)
include hb hw

omit hs h0 hH hJ hb in
private lemma dk_bij : Function.Bijective (dk w₀ q) := by
  have hi : Function.Injective (dk w₀ q) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [dk_apply] at hv
    have h1 := congrArg Prod.fst hv
    have h2 : v.2.2 = 0 := congrArg Prod.snd hv
    simp only [Prod.fst_zero] at h1
    have h3 : ((v.1 : ℂ) + v.2.1 * Complex.I) = 0 := by
      refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (sub_ne_zero.2 hw) ?_)
      have := Real.pi_pos
      exact_mod_cast (by nlinarith : (-(2 * π) : ℝ) ≠ 0)
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp at h4 h5
    exact Prod.ext h4 (Prod.ext h5 h2)
  have hr : Module.finrank ℝ WW = Module.finrank ℝ (ℂ × ℂ) := by
    simp [Complex.finrank_real_complex]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dk w₀ q).toLinearMap) hr).1 hi⟩

private lemma thG_bij : Function.Bijective ((th (Gc H Φ w₀ q).2).comp (fderiv ℝ (Gc H Φ w₀) q)) := by
  have h1 : Function.Bijective fun v => fderiv ℝ Φ (ka w₀ q) (dk w₀ q v) := hb.comp (dk_bij hw)
  have e : (fun v => fderiv ℝ Φ (ka w₀ q) (dk w₀ q v)) =
      (fun x : V 1 => Real.exp (2 * (Gc H Φ w₀ q).1) • x) ∘
        ((th (Gc H Φ w₀ q).2).comp (fderiv ℝ (Gc H Φ w₀) q)) := by
    ext1 v; exact chart_deriv hH hJ hs h0 v
  rw [e] at h1
  exact (Function.Bijective.of_comp_iff' (MulAction.bijective₀ (Real.exp_pos _).ne') _).1 h1

private lemma good_G : ((Gc H Φ w₀ q).2, fderiv ℝ (Gc H Φ w₀) q) ∈ Good := by
  refine ⟨?_, inv_of_bij (thG_bij hH hJ hs h0 hb hw)⟩
  have h1 := ((jtilde_isAlmostComplexOn H hH J hJ).2.2.2.1 _ h0).2
  intro h2
  rw [show proj H (Φ (ka w₀ q)) = 0 from h2, smul_zero] at h1
  exact h0 h1

/-- The pulled back structure is the chart structure in cylindrical coordinates. -/
private lemma dk_KK (v : WW) :
    dk w₀ q (KK (Jtilde H J) ((Gc H Φ w₀ q).2, fderiv ℝ (Gc H Φ w₀) q) v) =
      cj Φ (Jtilde H J) (ka w₀ q) (dk w₀ q v) := by
  apply hb.1
  have h1 := ((jtilde_isAlmostComplexOn H hH J hJ).2.2.2.1 _ h0).2
  have h2 : Jtilde H J (Φ (ka w₀ q)) = Jtilde H J (Gc H Φ w₀ q).2 := by
    conv_lhs => rw [h1]
    exact jtilde_smul_of_pos H hH J _ (Real.exp_pos _)
  rw [chart_deriv hH hJ hs h0, KK_spec (thG_bij hH hJ hs h0 hb hw)]
  show _ = fderiv ℝ Φ (ka w₀ q) ((fderiv ℝ Φ (ka w₀ q)).inverse
    (Jtilde H J (Φ (ka w₀ q)) (fderiv ℝ Φ (ka w₀ q) (dk w₀ q v))))
  rw [apply_inverse hb, h2, chart_deriv hH hJ hs h0, map_smul]

end chart

/-- The zeroth order coefficient in the direction `ζ`. -/
private lemma fderiv_dir {M : ℂ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)} (hM : DifferentiableAt ℝ M 0)
    (h1 : M 0 (1, 0) = (Complex.I, 0)) (hI : ∀ᶠ b in 𝓝 (0 : ℂ), M b (M b (1, 0)) = -(1, 0))
    (hI0 : ∀ x, M 0 (M 0 x) = -x) {E B : ℂ →L[ℝ] ℂ} (hE : ∀ v, E v = (M 0 (0, v)).2)
    (hB : B = fderiv ℝ (fun b => (M b (1, 0)).2) 0) (ζ : ℂ) :
    fderiv ℝ (fun b => (M b (ζ, 0)).2) 0 = ζ.re • B - ζ.im • E.comp B := by
  have hd : ∀ x v, fderiv ℝ (fun b => (M b x).2) 0 v = (fderiv ℝ M 0 v x).2 := fun x v => by
    have k := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp (0 : ℂ)
      (hM.hasFDerivAt.clm_apply (hasFDerivAt_const x (0 : ℂ)))
    have k' : HasFDerivAt (fun b => (M b x).2) _ 0 := k
    rw [k'.fderiv]; simp
  have hMI : M 0 (Complex.I, 0) = -(1, 0) := by rw [← h1, hI0]
  have hM0 : ∀ a : ℂ, (M 0 (a, 0)).2 = 0 := fun a => by
    have : ((a, 0) : ℂ × ℂ) = a.re • (1, 0) + a.im • (Complex.I, 0) :=
      Prod.ext (by apply Complex.ext <;> simp) (by simp)
    rw [this, map_add, map_smul, map_smul, h1, hMI]; simp
  ext1 v
  have k1 := hM.hasFDerivAt.clm_apply (hM.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℂ × ℂ) (0 : ℂ)))
  have k2 := congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => (L v).2)
    (k1.unique ((hasFDerivAt_const (-(1, 0) : ℂ × ℂ) (0 : ℂ)).congr_of_eventuallyEq hI))
  simp [h1] at k2
  have k3 : (M 0 (fderiv ℝ M 0 v (1, 0))).2 = E (B v) := by
    rw [hB, hd, hE]
    have : fderiv ℝ M 0 v (1, 0) = ((fderiv ℝ M 0 v (1, 0)).1, 0) + (0, (fderiv ℝ M 0 v (1, 0)).2) := by simp
    conv_lhs => rw [this]
    rw [map_add, Prod.snd_add, hM0, zero_add]
  rw [k3] at k2
  have hz : ((ζ, 0) : ℂ × ℂ) = ζ.re • (1, 0) + ζ.im • (Complex.I, 0) :=
    Prod.ext (by apply Complex.ext <;> simp) (by simp)
  rw [hd, hz, map_add, map_smul, map_smul]
  show ζ.re • (fderiv ℝ M 0 v (1, 0)).2 + ζ.im • (fderiv ℝ M 0 v (Complex.I, 0)).2 = ζ.re • B v - ζ.im • E (B v)
  have k4 : (fderiv ℝ M 0 v (Complex.I, 0)).2 = -E (B v) := by
    linear_combination k2
  rw [k4, hB, hd]; simp [sub_eq_add_neg]

end FRL

end

end FiniteEnergyPlane

/-! # The limit of a graph chart at a puncture -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRL
open JHolomorphic

private lemma loc_prod {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℕ → X → Y} {g : X → Y}
    {f' : ℕ → X → Z} {g' : X → Z} {O : Set X} (hO : IsOpen O) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O)
    (hg : ContDiffOn ℝ ∞ g O) (hf' : ∀ n, ContDiffOn ℝ ∞ (f' n) O) (hg' : ContDiffOn ℝ ∞ g' O)
    (h : TendstoCInftyLocOn f g O) (h' : TendstoCInftyLocOn f' g' O) :
    TendstoCInftyLocOn (fun n x => (f n x, f' n x)) (fun x => (g x, g' x)) O := by
  rw [loc_iff hO (fun n => (hf n).prodMk (hf' n)) (hg.prodMk hg')]
  intro K hK hKc m ε hε
  filter_upwards [(loc_iff hO hf hg).1 h K hK hKc m ε hε,
    (loc_iff hO hf' hg').1 h' K hK hKc m ε hε] with n h1 h2 x hx
  have hx' := hO.mem_nhds (hK hx)
  have k1 := (((hf n).sub hg).contDiffAt hx').of_le (nle m)
  have k2 := (((hf' n).sub hg').contDiffAt hx').of_le (nle m)
  have e : (fun x => (f n x, f' n x) - (g x, g' x)) = fun x => (f n x - g x, f' n x - g' x) := rfl
  rw [e, iteratedFDeriv_prodMk k1 k2 le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_lt (h1 x hx) (h2 x hx)

/-- The model of the chart. -/
private def Gm (T : ℝ) (Ψ : ℝ × ℂ → RV) (q : WW) : RV := ((-(T * q.1), (0 : V 1)) + Ψ (q.2.1, q.2.2) : RV)

variable {T : ℝ} {Ψ : ℝ × ℂ → RV} (hΨ : ContDiff ℝ ∞ Ψ)

private lemma Gm_snd (q : WW) : (Gm T Ψ q).2 = (Ψ q.2).2 := by simp [Gm]

private lemma Gm_shift (h : ℝ) (q : WW) : Gm T Ψ (q.1 + h, q.2) = Gm T Ψ q + (-(T * h), 0) := by
  refine Prod.ext ?_ ?_ <;> simp [Gm]; ring

private lemma dGm_shift (h : ℝ) (q : WW) : fderiv ℝ (Gm T Ψ) (q.1 + h, q.2) = fderiv ℝ (Gm T Ψ) q := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := Gm T Ψ) (x := q) (h, 0)
  have e : ∀ q : WW, q + (h, 0) = (q.1 + h, q.2) := fun q => Prod.ext rfl (by simp)
  have e2 : (fun q => Gm T Ψ (q + (h, 0))) = fun q => Gm T Ψ q + (-(T * h), 0) := by
    ext1 q; rw [e, Gm_shift]
  rw [e2, fderiv_add_const, e] at h1
  exact h1.symm

private lemma Gm_per (hp : ∀ (t : ℝ) (b : ℂ), Ψ (t + 1, b) = Ψ (t, b)) (s t : ℝ) (b : ℂ) :
    fderiv ℝ (Gm T Ψ) (s, t + 1, b) = fderiv ℝ (Gm T Ψ) (s, t, b) := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := Gm T Ψ) (x := (s, t, b)) (0, 1, 0)
  have e : ∀ q : WW, q + (0, 1, 0) = (q.1, q.2.1 + 1, q.2.2) := fun q =>
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have e2 : (fun q => Gm T Ψ (q + (0, 1, 0))) = Gm T Ψ := by
    ext1 q; rw [e]; simp only [Gm, hp]
  rw [e2, e] at h1
  exact h1.symm

include hΨ

private lemma contDiff_Gm : ContDiff ℝ ∞ (Gm T Ψ) := by
  have h1 : ContDiff ℝ ∞ fun q : WW => ((-(T * q.1), (0 : V 1)) : RV) :=
    (contDiff_const.mul contDiff_fst).neg.prodMk contDiff_const
  exact h1.add (hΨ.comp contDiff_snd)

private lemma hasF_Gm (q : WW) (v : WW) : fderiv ℝ (Gm T Ψ) q v = (-(T * v.1), 0) + fderiv ℝ Ψ q.2 v.2 := by
  have h1 : HasFDerivAt (fun q : WW => ((-(T * q.1), (0 : V 1)) : RV)) _ q :=
    ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).hasFDerivAt (x := q)).const_mul T).neg).prodMk
      (hasFDerivAt_const (0 : V 1) q)
  have h2 : HasFDerivAt (fun q : WW => Ψ q.2) _ q :=
    ((hΨ.differentiable (by simp) q.2).hasFDerivAt).comp q hasFDerivAt_snd
  have h3 : HasFDerivAt (Gm T Ψ) _ q := h1.add h2
  rw [h3.fderiv]
  refine Prod.ext ?_ ?_ <;> simp

private lemma dy (p : ℝ × ℂ) (v : ℝ × ℂ) : fderiv ℝ (fun p => (Ψ p).2) p v = (fderiv ℝ Ψ p v).2 := by
  have h : HasFDerivAt (fun p => (Ψ p).2) _ p :=
    (ContinuousLinearMap.snd ℝ ℝ (V 1)).hasFDerivAt.comp p (hΨ.differentiable (by simp) p).hasFDerivAt
  rw [h.fderiv]; rfl

section lim
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  {c : ℝ} (hS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (Ψ (t, b)).2 = 1)
include hH

omit hΨ in
private lemma ne0 {x : V 1} (hx : H x = 1) : x ≠ 0 := fun h => by
  have := hH.2.2 x hx
  rw [h] at this; simp at this

omit hΨ in
private lemma th_zero {x : V 1} (hx : H x = 1) {p : RV} (hp : fderiv ℝ H x p.2 = 0) (h : th x p = 0) : p = 0 := by
  have h1 := congrArg (fderiv ℝ H x) h
  rw [th_apply, map_add, map_smul, hp, map_zero, add_zero, smul_eq_mul] at h1
  have h2 : p.1 = 0 := by
    have := (mul_eq_zero.1 h1).resolve_right (hH.2.2 x hx).ne'; linarith
  rw [th_apply, h2] at h
  exact Prod.ext h2 (by simpa using h)

include hS

private lemma tan (q : WW) (hq : q.2.2 ∈ ball (0 : ℂ) c) (v : WW) :
    fderiv ℝ H (Ψ q.2).2 (fderiv ℝ (Gm T Ψ) q v).2 = 0 := by
  have h1 : HasFDerivAt (fun p => (Ψ p).2) _ q.2 :=
    (ContinuousLinearMap.snd ℝ ℝ (V 1)).hasFDerivAt.comp q.2 (hΨ.differentiable (by simp) q.2).hasFDerivAt
  have h2 := (hH.1.differentiable (by simp) (Ψ q.2).2).hasFDerivAt.comp q.2 h1
  have hU : IsOpen (univ ×ˢ ball (0 : ℂ) c : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_ball
  have e : (H ∘ fun p => (Ψ p).2) =ᶠ[𝓝 q.2] fun _ => 1 := by
    filter_upwards [hU.mem_nhds (show q.2 ∈ _ from ⟨trivial, hq⟩)] with p hp using hS p.1 p.2 hp.2
  have h3 := h2.unique ((hasFDerivAt_const (1 : ℝ) q.2).congr_of_eventuallyEq e)
  rw [hasF_Gm hΨ, Prod.snd_add, zero_add]
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L v.2) h3

variable (hi : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, Function.Injective (fderiv ℝ (Gm T Ψ) (0, t, b)))
include hi

private lemma bij_lim (q : WW) (hq : q.2.2 ∈ ball (0 : ℂ) c) :
    Function.Bijective ((th (Ψ q.2).2).comp (fderiv ℝ (Gm T Ψ) q)) := by
  have hinj : Function.Injective ((th (Ψ q.2).2).comp (fderiv ℝ (Gm T Ψ) q)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := th_zero hH (hS _ _ hq) (tan hΨ hH hS q hq v) hv
    have h2 := dGm_shift (T := T) (Ψ := Ψ) q.1 (0, q.2)
    simp only [zero_add] at h2
    have h3 := hi q.2.1 q.2.2 hq
    refine (injective_iff_map_eq_zero _).1 h3 v ?_
    rw [← h1]
    exact congrArg (fun L : WW →L[ℝ] RV => L v) h2.symm
  have hr : Module.finrank ℝ WW = Module.finrank ℝ (V 1) := by
    simp [Complex.finrank_real_complex, V]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((th (Ψ q.2).2).comp (fderiv ℝ (Gm T Ψ) q)).toLinearMap) hr).1 hinj⟩

/-- The structure in the limit. -/
private def FI (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (T : ℝ) (Ψ : ℝ × ℂ → RV) (q : WW) : WW →L[ℝ] WW :=
  KK (Jtilde H J) ((Gm T Ψ q).2, fderiv ℝ (Gm T Ψ) q)

private lemma good_lim (q : WW) (hq : q.2.2 ∈ ball (0 : ℂ) c) :
    ((Gm T Ψ q).2, fderiv ℝ (Gm T Ψ) q) ∈ Good := by
  rw [Gm_snd]
  exact ⟨ne0 hH (hS _ _ hq), inv_of_bij (bij_lim hΨ hH hS hi q hq)⟩

/-- The image of the end direction. -/
private lemma FI_one (q : WW) (hq : q.2.2 ∈ ball (0 : ℂ) c) :
    fderiv ℝ (fun p => (Ψ p).2) q.2 (FI H J T Ψ q (1, 0, 0)).2 = -(T • reeb H (Ψ q.2).2) := by
  have hx : H (Ψ q.2).2 = 1 := hS q.2.1 q.2.2 hq
  set x := (Ψ q.2).2 with dx
  have h1 := KK_spec (K := Jtilde H J) (bij_lim hΨ hH hS hi q hq) (1, 0, 0)
  have h2 : fderiv ℝ (Gm T Ψ) q (1, 0, 0) = (-T, 0) := by
    rw [hasF_Gm hΨ]; simp; exact map_zero (fderiv ℝ Ψ q.2)
  have h3 := (jtilde_apply_radial_reeb_xi H hH J x (ne0 hH hx)).1
  have h4 := frm_scale_one H hH x hx
  rw [h4.1, h4.2, inv_one, one_smul] at h3
  have h5 : th x (-T, 0) = (-T) • ((2 : ℝ) • x) := by rw [th_apply]; simp; module
  rw [h2, ← dx, h5, map_smul, h3] at h1
  have e : FI H J T Ψ q = KK (Jtilde H J) (x, fderiv ℝ (Gm T Ψ) q) := by rw [FI, Gm_snd]
  rw [← e] at h1
  set w := FI H J T Ψ q (1, 0, 0)
  have h6 : th x (fderiv ℝ (Gm T Ψ) q w - (0, (-T) • reeb H x)) = 0 := by
    rw [map_sub, h1, th_apply]; simp
  have h7 := th_zero hH hx (p := fderiv ℝ (Gm T Ψ) q w - (0, (-T) • reeb H x)) (by
    rw [Prod.snd_sub, map_sub, tan hΨ hH hS q hq w]
    show 0 - fderiv ℝ H x ((-T) • reeb H x) = 0
    rw [map_smul, (reeb_spec H hH x hx).2.2.1]; simp) h6
  have h8 := congrArg Prod.snd (sub_eq_zero.1 h7)
  rw [hasF_Gm hΨ, Prod.snd_add, zero_add, ← dy hΨ] at h8
  rw [h8]; simp

omit hH hS hi hΨ in
private lemma FI_shift (s : ℝ) (p : ℝ × ℂ) : FI H J T Ψ (s, p) = FI H J T Ψ (0, p) := by
  have h2 := dGm_shift (T := T) (Ψ := Ψ) s (0, p)
  simp only [zero_add] at h2
  rw [FI, FI, h2, Gm_snd, Gm_snd]

omit hH hS hi hΨ in
private lemma FI_per (hp : ∀ (t : ℝ) (b : ℂ), Ψ (t + 1, b) = Ψ (t, b)) (s t : ℝ) (b : ℂ) :
    FI H J T Ψ (s, t + 1, b) = FI H J T Ψ (s, t, b) := by
  rw [FI, FI, Gm_per hp, Gm_snd, Gm_snd]
  simp only [hp]

private lemma contDiffOn_FI (hJ : IsCompatibleXiStructure H J) :
    ContDiffOn ℝ ∞ (FI H J T Ψ) (univ ×ˢ (univ ×ˢ ball (0 : ℂ) c)) := by
  have h1 : ContDiff ℝ ∞ fun q : WW => ((Gm T Ψ q).2, fderiv ℝ (Gm T Ψ) q) :=
    (contDiff_snd.comp (contDiff_Gm hΨ)).prodMk ((contDiff_Gm hΨ).fderiv_right (by simp))
  exact (contDiffOn_KK (jtilde_isAlmostComplexOn H hH J hJ).1.2.1).comp h1.contDiffOn
    fun q hq => good_lim hΨ hH hS hi q hq.2.2

end lim

end FRL

end

end FiniteEnergyPlane

/-! # Convergence of the chart structure along the end -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRL
open JHolomorphic


private def Dom (s₀ c : ℝ) : Set WW := Ioi s₀ ×ˢ (univ ×ˢ ball (0 : ℂ) c)
private def OO (c : ℝ) : Set WW := Ioo (-1 : ℝ) 1 ×ˢ (univ ×ˢ ball (0 : ℂ) c)

private lemma isOpen_Dom (s₀ c : ℝ) : IsOpen (Dom s₀ c) := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
private lemma isOpen_OO (c : ℝ) : IsOpen (OO c) := isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball)

private lemma cyl_region {w₀ : ℂ} {Γ₀ : Finset ℂ} (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (hw : w₀ ∈ Γ₀) :
    ∃ s₀ : ℝ, ∀ s > s₀, ∀ t, cylEndAt w₀ s t ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  have hU : IsOpen (ball (0 : ℂ) 1 \ ((Γ₀.erase w₀ : Finset ℂ) : Set ℂ)) :=
    isOpen_ball.sdiff (Finset.finite_toSet _).isClosed
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU w₀ ⟨hΓ hw, by simp⟩
  refine ⟨-Real.log r / (2 * π), fun s hs t => ?_⟩
  have h1 : cylEndAt w₀ s t ∈ ball w₀ r := by
    rw [mem_ball, dist_eq_norm, norm_cyl_sub, ← Real.lt_log_iff_exp_lt hr]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hs
    linarith
  have h2 := hrU h1
  refine ⟨h2.1, fun h3 => h2.2 ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨cyl_ne w₀ s t, h3⟩)

/-- The chart structure along the end. -/
private def FF (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (Φ : ℂ × ℂ → V 1) (w₀ : ℂ) (q : WW) : WW →L[ℝ] WW :=
  KK (Jtilde H J) ((Gc H Φ w₀ q).2, fderiv ℝ (Gc H Φ w₀) q)

section conv
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J) {Φ : ℂ × ℂ → V 1} {w₀ : ℂ} {s₀ c : ℝ}
  (hreg : ∀ q ∈ Dom s₀ c, ContDiffAt ℝ ∞ Φ (ka w₀ q) ∧ Φ (ka w₀ q) ≠ 0 ∧
    Function.Bijective (fderiv ℝ Φ (ka w₀ q)))
include hH hreg

private lemma contDiffOn_Gc : ContDiffOn ℝ ∞ (Gc H Φ w₀) (Dom s₀ c) := fun q hq =>
  (contDiffAt_Gc hH (hreg q hq).1 (hreg q hq).2.1).contDiffWithinAt

include hJ

private lemma good_FF (q : WW) (hq : q ∈ Dom s₀ c) :
    ((Gc H Φ w₀ q).2, fderiv ℝ (Gc H Φ w₀) q) ∈ Good :=
  good_G hH hJ (hreg q hq).1 (hreg q hq).2.1 (hreg q hq).2.2 (cyl_ne w₀ _ _)

private lemma contDiffOn_FF : ContDiffOn ℝ ∞ (FF H J Φ w₀) (Dom s₀ c) := by
  have h := contDiffOn_Gc hH hreg
  have h1 : ContDiffOn ℝ ∞ (fun q => ((Gc H Φ w₀ q).2, fderiv ℝ (Gc H Φ w₀) q)) (Dom s₀ c) :=
    h.snd.prodMk (h.fderiv_of_isOpen (isOpen_Dom _ _) (by simp))
  exact (contDiffOn_KK (jtilde_isAlmostComplexOn H hH J hJ).1.2.1).comp h1 (good_FF hH hJ hreg)

variable {T : ℝ} {Ψ : ℝ × ℂ → RV} (hΨ : ContDiff ℝ ∞ Ψ)
  (hS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (Ψ (t, b)).2 = 1)
  (hi : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, Function.Injective (fderiv ℝ (Gm T Ψ) (0, t, b)))
  (hch : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => Gc H Φ w₀ q - Gm T Ψ q) (s, t, b)‖ < ε)
include hΨ hS hi hch

omit hH hreg hJ hΨ hS hi hch in
private lemma shift_maps {a : ℝ} (ha : s₀ + 1 ≤ a) : MapsTo (fun q : WW => (q.1 + a, q.2)) (OO c) (Dom s₀ c) :=
  fun q hq => ⟨by have := hq.1.1; show s₀ < q.1 + a; linarith, hq.2⟩

omit hH hreg hJ hΨ hS hi hch in
private lemma contDiff_shift (a : ℝ) : ContDiff ℝ ∞ (fun q : WW => (q.1 + a, q.2)) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd

private lemma conv (σ : ℕ → ℝ) (hσ : ∀ n, s₀ + 1 ≤ σ n) (hσt : Tendsto σ atTop atTop) :
    TendstoCInftyLocOn (fun n (q : WW) => FF H J Φ w₀ (q.1 + σ n, q.2)) (FI H J T Ψ) (OO c) := by
  have hO := isOpen_OO c
  have hG := contDiffOn_Gc hH hreg
  have hM : ContDiff ℝ ∞ (Gm T Ψ) := contDiff_Gm hΨ
  let p : ℕ → WW → RV := fun n q => Gc H Φ w₀ (q.1 + σ n, q.2) + ((T * σ n, 0) : RV)
  have hp : ∀ n, ContDiffOn ℝ ∞ (p n) (OO c) := fun n =>
    (hG.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))).add contDiffOn_const
  have h1 := shiftC (Gc H Φ w₀) (Gm T Ψ) s₀ c hG hM.contDiffOn hch σ hσ hσt
  have hk : ∀ n, ContDiffOn ℝ ∞ (fun q : WW => Gc H Φ w₀ (q.1 + σ n, q.2) - Gm T Ψ (q.1 + σ n, q.2))
      (OO c) := fun n => (hG.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))).sub
    (hM.comp (contDiff_shift _)).contDiffOn
  have h2 : TendstoCInftyLocOn p (Gm T Ψ) (OO c) := by
    refine (loc_iff hO hp hM.contDiffOn).2 fun K hK hKc m ε hε => ?_
    have h1' := (loc_iff hO hk contDiffOn_const).1 h1 K hK hKc m ε hε
    filter_upwards [h1'] with n hn x hx
    have e : (fun x => p n x - Gm T Ψ x) = fun q : WW =>
        Gc H Φ w₀ (q.1 + σ n, q.2) - Gm T Ψ (q.1 + σ n, q.2) - 0 := by
      ext1 q
      rw [Gm_shift, sub_zero]
      show Gc H Φ w₀ (q.1 + σ n, q.2) + ((T * σ n, 0) : RV) - Gm T Ψ q = _
      refine Prod.ext ?_ ?_ <;> simp
      ring
    rw [e]; exact hn x hx
  have hd : ∀ {a : WW → RV}, ContDiffOn ℝ ∞ a (OO c) → ContDiffOn ℝ ∞ (fderiv ℝ a) (OO c) := fun ha =>
    ha.fderiv_of_isOpen hO (by simp)
  have h3 := loc_fderiv hO hp hM.contDiffOn h2
  have h4 := loc_clm (ContinuousLinearMap.snd ℝ ℝ (V 1)) hO hp hM.contDiffOn h2
  have h5 := loc_prod hO (fun n => (hp n).snd) hM.contDiffOn.snd (fun n => hd (hp n)) (hd hM.contDiffOn) h4 h3
  have he : ∀ n (q : WW), ((p n q).2, fderiv ℝ (p n) q) =
      ((Gc H Φ w₀ (q.1 + σ n, q.2)).2, fderiv ℝ (Gc H Φ w₀) (q.1 + σ n, q.2)) := fun n q => by
    refine Prod.ext (by simp [p]) ?_
    have e : ∀ q : WW, q + (σ n, 0) = (q.1 + σ n, q.2) := fun q => Prod.ext rfl (by simp)
    have e2 : p n = fun q => (fun q => Gc H Φ w₀ (q + (σ n, 0))) q + ((T * σ n, 0) : RV) := by
      ext1 q; simp only [e, p]
    show fderiv ℝ (p n) q = _
    rw [e2, fderiv_add_const, fderiv_comp_add_right, e]
  have hK := contDiffOn_KK (jtilde_isAlmostComplexOn H hH J hJ).1.2.1
  have h6 := tendstoCInftyLocOn_comp hO isOpen_Good _ _ (fun _ => KK (Jtilde H J)) (KK (Jtilde H J))
    (fun n => (hp n).snd.prodMk (hd (hp n))) (hM.contDiffOn.snd.prodMk (hd hM.contDiffOn))
    (fun _ => hK) hK (fun n q hq => by
      show ((p n q).2, fderiv ℝ (p n) q) ∈ Good
      rw [he]; exact good_FF hH hJ hreg _ (shift_maps (hσ n) hq))
    (fun q hq => good_lim hΨ hH hS hi q hq.2.2) h5 (loc_const _ _)
  refine loc_congr hO h6 (fun n q _ => ?_) (fun q _ => rfl)
  show _ = KK (Jtilde H J) ((p n q).2, fderiv ℝ (p n) q)
  rw [he]; rfl

end conv

/-! ### Values on the zero section -/

private lemma dk_snd (w₀ : ℂ) (q v : WW) : (dk w₀ q v).2 = v.2.2 := by rw [dk_apply]

private lemma chart_pt {H : V 1 → ℝ} {Φ : ℂ × ℂ → V 1} {w₀ : ℂ} {c T : ℝ} {Ψ : ℝ × ℂ → RV}
    (hch : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => Gc H Φ w₀ q - Gm T Ψ q) (s, t, b)‖ < ε) (t : ℝ) {b : ℂ}
    (hb : b ∈ ball (0 : ℂ) c) :
    Tendsto (fun s : ℝ => Gc H Φ w₀ (s, t, b) - Gm T Ψ (s, t, b)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, h⟩ := hch 0 ε hε
  filter_upwards [eventually_ge_atTop S] with s hs
  have := h s hs t b hb
  rwa [norm_iteratedFDeriv_zero, ← dist_zero_right] at this

private lemma lim_S {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
    (hJ : IsCompatibleXiStructure H J) {Φ : ℂ × ℂ → V 1} {w₀ : ℂ} {s₀ c T : ℝ} {Ψ : ℝ × ℂ → RV}
    (h0 : ∀ q ∈ Dom s₀ c, Φ (ka w₀ q) ≠ 0) (t : ℝ) {b : ℂ} (hb : b ∈ ball (0 : ℂ) c)
    (h : Tendsto (fun s : ℝ => Gc H Φ w₀ (s, t, b) - Gm T Ψ (s, t, b)) atTop (𝓝 0)) :
    H (Ψ (t, b)).2 = 1 := by
  have h1 : Tendsto (fun s : ℝ => (Gc H Φ w₀ (s, t, b)).2) atTop (𝓝 (Ψ (t, b)).2) := by
    have := ((continuous_snd.tendsto _).comp h).add_const (Ψ (t, b)).2
    simpa [Function.comp_def, Gm_snd] using this
  refine tendsto_nhds_unique ((hH.1.continuous.tendsto _).comp h1)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop s₀] with s hs
  exact ((jtilde_isAlmostComplexOn H hH J hJ).2.2.2.1 _ (h0 (s, t, b) ⟨hs, trivial, hb⟩)).1.symm

private lemma unif_pt {F : Type*} [NormedAddCommGroup F] {f : ℝ × ℝ → F} (h : TendstoZeroUnif f) (t : ℝ) :
    Tendsto (fun s : ℝ => f (s, t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, h⟩ := h (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop S] with s hs
  rw [dist_zero_right]; linarith [h s hs t]

private lemma pin {H : V 1 → ℝ} {Φ : ℂ × ℂ → V 1} {w₀ : ℂ} {u₀ : ℂ → V 1} {s₀ T : ℝ} {Ψ : ℝ × ℂ → RV}
    (hu : ∀ s > s₀, ∀ t, Φ (cylEndAt w₀ s t, 0) = u₀ (cylEndAt w₀ s t))
    (h : ∀ t, Tendsto (fun s : ℝ => Gc H Φ w₀ (s, t, 0) - Gm T Ψ (s, t, 0)) atTop (𝓝 0))
    (Q : ReebOrbit H) (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    T = Q.T ∧ ∃ c₀ : ℝ, ∀ t, (Ψ (t, 0)).2 = Q.x (-(Q.T * t) + c₀) := by
  obtain ⟨d, c₀, b, hb, h1, h2⟩ := hend
  constructor
  · suffices hT : ∀ t : ℝ, T = Q.T from hT 0
    intro t
    have k1 := (unif_pt h1 t).sub ((continuous_fst.tendsto _).comp (h t))
    have k2 : Tendsto (fun s : ℝ => (Q.T - T) * s + ((Ψ (t, 0)).1 - d)) atTop (𝓝 0) := by
      have e0 : (0 : ℝ) = 0 - (0 : RV).1 := by simp
      rw [e0]
      refine k1.congr' ?_
      filter_upwards [eventually_gt_atTop s₀] with s hs
      simp only [Function.comp_apply, Gc, Gm, ka, symplCoord, endA, hu s hs, Prod.fst_sub, Prod.fst_add]
      ring
    have k3 := (k2.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub k2
    have k4 : Tendsto (fun _ : ℝ => Q.T - T) atTop (𝓝 (0 - 0)) := k3.congr fun s => by
      simp only [Function.comp_apply, id]; ring
    have := tendsto_nhds_unique tendsto_const_nhds k4
    linarith
  · refine ⟨c₀, fun t => ?_⟩
    have k1 := unif_pt h2 t
    have k2 : Tendsto (fun s : ℝ => endW H u₀ (cylEndAt w₀) (s, t) - Q.x (-1 * Q.T * t + c₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 k1)
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hb.le hs))
    have k3 := k2.sub ((continuous_snd.tendsto _).comp (h t))
    have k4 : Tendsto (fun _ : ℝ => (Ψ (t, 0)).2 - Q.x (-1 * Q.T * t + c₀)) atTop (𝓝 (0 - (0 : RV).2)) := by
      refine k3.congr' ?_
      filter_upwards [eventually_gt_atTop s₀] with s hs
      simp only [Function.comp_apply, Gc, Gm, ka, symplCoord, endW, hu s hs, Prod.snd_sub, Prod.snd_add]
      abel
    have k5 := tendsto_nhds_unique tendsto_const_nhds k4
    rw [Prod.snd_zero, sub_zero, sub_eq_zero] at k5
    rw [k5]; congr 1; ring

section zero
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J) {Φ : ℂ × ℂ → V 1} {w₀ : ℂ} {s₀ c : ℝ} (hc : 0 < c)
  (hreg : ∀ q ∈ Dom s₀ c, ContDiffAt ℝ ∞ Φ (ka w₀ q) ∧ Φ (ka w₀ q) ≠ 0 ∧
    Function.Bijective (fderiv ℝ Φ (ka w₀ q)))
include hH hJ hreg

private lemma FF_dk (q : WW) (hq : q ∈ Dom s₀ c) (v : WW) :
    dk w₀ q (FF H J Φ w₀ q v) = cj Φ (Jtilde H J) (ka w₀ q) (dk w₀ q v) :=
  dk_KK hH hJ (hreg q hq).1 (hreg q hq).2.1 (hreg q hq).2.2 (cyl_ne w₀ _ _) v

private lemma FF_snd (q : WW) (hq : q ∈ Dom s₀ c) (v : WW) :
    (FF H J Φ w₀ q v).2.2 = (cj Φ (Jtilde H J) (ka w₀ q) (dk w₀ q v)).2 := by
  rw [← FF_dk hH hJ hreg q hq, dk_snd]

include hc

private lemma E_eq {s : ℝ} (hs : s₀ < s) (t : ℝ) (v : ℂ) : (FF H J Φ w₀ (s, t, 0) (0, 0, v)).2.2 =
    (cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (0, v)).2 := by
  rw [FF_snd hH hJ hreg (s, t, 0) ⟨hs, trivial, mem_ball_self hc⟩, dk_apply]
  simp [ka]

variable {u₀ : ℂ → V 1} {s t : ℝ} (hs : s₀ < s)
  (hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 (cylEndAt w₀ s t)] u₀)
  (hu : dbarJ (Jtilde H J) u₀ (cylEndAt w₀ s t) = 0)
include hs hev hu

private lemma cj_one' : cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (1, 0) = (Complex.I, 0) := by
  have h := hreg (s, t, 0) ⟨hs, trivial, mem_ball_self hc⟩
  have h0 : Φ (cylEndAt w₀ s t, 0) = u₀ (cylEndAt w₀ s t) := hev.self_of_nhds
  exact cj_one Φ (Jtilde H J) u₀ _ (h.1.differentiableAt (by simp)) h.2.2 hev
    ((jtilde_isAlmostComplexOn H hH J hJ).1.2.2 _ (by rw [← h0]; exact h.2.1)) hu

omit hs hev hu hc in
private lemma cj_sq' (q : WW) (hq : q ∈ Dom s₀ c) (x : ℂ × ℂ) :
    cj Φ (Jtilde H J) (ka w₀ q) (cj Φ (Jtilde H J) (ka w₀ q) x) = -x :=
  cj_sq Φ (Jtilde H J) _ (hreg q hq).2.2 ((jtilde_isAlmostComplexOn H hH J hJ).1.2.2 _ (hreg q hq).2.1) x

private lemma FF_one : FF H J Φ w₀ (s, t, 0) (1, 0, 0) = (0, 1, 0) := by
  have hq : ((s, t, 0) : WW) ∈ Dom s₀ c := ⟨hs, trivial, mem_ball_self hc⟩
  apply (dk_bij (q := (s, t, 0)) (cyl_ne w₀ s t)).1
  have h1 := cj_one' hH hJ hc hreg hs hev hu
  have h2 : cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (Complex.I, 0) = -(1, 0) := by
    rw [← h1]; exact cj_sq' hH hJ hreg _ hq _
  rw [FF_dk hH hJ hreg _ hq, dk_apply, dk_apply]
  set ζ : ℂ := (cylEndAt w₀ s t - w₀) * (-(2 * π)) with hζ
  have h3 : ((ζ, 0) : ℂ × ℂ) = ζ.re • (1, 0) + ζ.im • (Complex.I, 0) :=
    Prod.ext (by apply Complex.ext <;> simp) (by simp)
  show cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (ζ * (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I), 0) =
    (ζ * (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I), 0)
  rw [show ζ * (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = ζ by simp, h3, map_add, map_smul, map_smul, h1, h2]
  refine Prod.ext ?_ (by simp)
  apply Complex.ext <;> simp

omit hs hev hu in
private lemma M_diff (hs : s₀ < s) :
    DifferentiableAt ℝ (fun b : ℂ => cj Φ (Jtilde H J) (cylEndAt w₀ s t, b)) 0 := by
  have h := hreg (s, t, 0) ⟨hs, trivial, mem_ball_self hc⟩
  have hj := (jtilde_isAlmostComplexOn H hH J hJ).1
  have h1 : ContDiffAt ℝ ∞ (cj Φ (Jtilde H J)) (cylEndAt w₀ s t, 0) := contDiffAt_cj Φ (Jtilde H J) _ h.1 h.2.2
    (hj.2.1.contDiffAt (hj.1.mem_nhds h.2.1))
  exact (h1.differentiableAt (by simp)).comp (0 : ℂ)
    ((differentiableAt_const _).prodMk differentiableAt_id)

omit hs hev hu in
private lemma B_ev (hs : s₀ < s) : (fun b : ℂ => (FF H J Φ w₀ (s, t, b) (1, 0, 0)).2.2) =ᶠ[𝓝 0]
    fun b => (cj Φ (Jtilde H J) (cylEndAt w₀ s t, b) ((cylEndAt w₀ s t - w₀) * (-(2 * π)), 0)).2 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) hc] with b hb
  rw [FF_snd hH hJ hreg (s, t, b) ⟨hs, trivial, hb⟩, dk_apply]
  simp [ka]

private lemma B_dir {A B : ℂ →L[ℝ] ℂ} (hE : ∀ v, A v = (cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (0, v)).2)
    (hB : B = fderiv ℝ (fun b : ℂ => (cj Φ (Jtilde H J) (cylEndAt w₀ s t, b) (1, 0)).2) 0) (ζ : ℂ) :
    fderiv ℝ (fun b => (cj Φ (Jtilde H J) (cylEndAt w₀ s t, b) (ζ, 0)).2) 0 =
      ζ.re • B - ζ.im • A.comp B := by
  have h1 : ∀ᶠ b in 𝓝 (0 : ℂ), cj Φ (Jtilde H J) (cylEndAt w₀ s t, b)
      (cj Φ (Jtilde H J) (cylEndAt w₀ s t, b) (1, 0)) = -(1, 0) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hc] with b hb
    exact cj_sq' hH hJ hreg (s, t, b) ⟨hs, trivial, hb⟩ (1, 0)
  have h2 : ∀ x, cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) x) = -x :=
    fun x => cj_sq' hH hJ hreg (s, t, 0) ⟨hs, trivial, mem_ball_self hc⟩ x
  exact fderiv_dir (M := fun b : ℂ => cj Φ (Jtilde H J) (cylEndAt w₀ s t, b)) (M_diff hH hJ hc hreg hs)
    (cj_one' hH hJ hc hreg hs hev hu) h1 h2 hE hB ζ

omit hH hJ hc hreg hs hev hu in
private lemma cyl_coef (E B : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) (hz : cylEndAt w₀ s t = z) :
    ((z - w₀) * (-(2 * π))).re • B z - ((z - w₀) * (-(2 * π))).im • (E z).comp (B z) =
      cylCRCoeff E B w₀ (s, t) := by
  have h1 : ((z - w₀) * (-(2 * π))).re = -(2 * π) * (z - w₀).re := by simp; ring
  have h2 : ((z - w₀) * (-(2 * π))).im = -(2 * π) * (z - w₀).im := by simp; ring
  rw [h1, h2]
  simp only [cylCRCoeff, hz, smul_sub, mul_smul]

private lemma B_eq {E B : ℂ → ℂ →L[ℝ] ℂ}
    (hE : ∀ v, E (cylEndAt w₀ s t) v = (cj Φ (Jtilde H J) (cylEndAt w₀ s t, 0) (0, v)).2)
    (hB : B (cylEndAt w₀ s t) = fderiv ℝ (fun b : ℂ => (cj Φ (Jtilde H J) (cylEndAt w₀ s t, b) (1, 0)).2) 0) :
    fderiv ℝ (fun b : ℂ => (FF H J Φ w₀ (s, t, b) (1, 0, 0)).2.2) 0 = cylCRCoeff E B w₀ (s, t) :=
  (B_ev hH hJ hc hreg hs).fderiv_eq.trans
    ((B_dir hH hJ hc hreg hs hev hu hE hB _).trans (cyl_coef E B _ rfl))

end zero

end FRL

end

end FiniteEnergyPlane

/-! # Limits of the coefficients -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRL
open JHolomorphic

/-- `b ↦ (0, 0, b)`. -/
private def jb : ℂ →L[ℝ] WW := (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
/-- `(s, t, b) ↦ b`. -/
private def pb : WW →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))

/-- The fibre block. -/
private def LE : (WW →L[ℝ] WW) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ WW ℂ pb).comp ((ContinuousLinearMap.compL ℝ ℂ WW WW).flip jb)
/-- The fibre component of the image of the end direction. -/
private def LB : (WW →L[ℝ] WW) →L[ℝ] ℂ := pb.comp (ContinuousLinearMap.apply ℝ WW ((1, 0, 0) : WW))
/-- Restriction to the fibre direction. -/
private def LR : (WW →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) := (ContinuousLinearMap.compL ℝ ℂ WW ℂ).flip jb

private lemma LE_apply (A : WW →L[ℝ] WW) (v : ℂ) : LE A v = (A (0, 0, v)).2.2 := rfl
private lemma LB_apply (A : WW →L[ℝ] WW) : LB A = (A (1, 0, 0)).2.2 := rfl

private lemma LR_fderiv {g : WW → ℂ} {s t : ℝ} (hg : DifferentiableAt ℝ g (s, t, 0)) :
    LR (fderiv ℝ g (s, t, 0)) = fderiv ℝ (fun b : ℂ => g (s, t, b)) 0 := by
  have h1 : HasFDerivAt (fun b : ℂ => ((s, t, b) : WW)) jb 0 :=
    (hasFDerivAt_prodMk_right s ((t, 0) : ℝ × ℂ)).comp (0 : ℂ) (hasFDerivAt_prodMk_right t (0 : ℂ))
  exact (HasFDerivAt.comp (0 : ℂ) hg.hasFDerivAt h1).fderiv.symm

private lemma contDiff_zs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1, p.2, 0) : WW)) :=
  contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)

private lemma slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → WW → F} {g : WW → F} {c : ℝ}
    (hc : 0 < c) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (OO c)) (hg : ContDiffOn ℝ ∞ g (OO c))
    (h : TendstoCInftyLocOn f g (OO c)) :
    TendstoCInftyLocOn (fun n (p : ℝ × ℝ) => f n (p.1, p.2, 0)) (fun p => g (p.1, p.2, 0))
      (Ioo (-1) 1 ×ˢ univ) :=
  have hm : MapsTo (fun p : ℝ × ℝ => ((p.1, p.2, 0) : WW)) (Ioo (-1) 1 ×ˢ univ) (OO c) :=
    fun _ hp => ⟨hp.1, trivial, mem_ball_self hc⟩
  tendstoCInftyLocOn_comp (isOpen_Ioo.prod isOpen_univ) (isOpen_OO c)
    (fun _ (p : ℝ × ℝ) => ((p.1, p.2, 0) : WW)) (fun p : ℝ × ℝ => ((p.1, p.2, 0) : WW)) f g (fun _ => contDiff_zs.contDiffOn) contDiff_zs.contDiffOn hf hg (fun _ => hm) hm
    (loc_const _ _) h

/-- Convergence of all shifts of a function of the chart structure gives convergence on the end. -/
private lemma zero_of_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : WW → F} {g : WW → F}
    {s₀ c : ℝ} (hc : 0 < c) (ha : ContDiffOn ℝ ∞ a (Dom s₀ c)) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ (univ ×ˢ ball 0 c)))
    (hs : ∀ s t, g (s, t, 0) = g (0, t, 0))
    (h : ∀ σ : ℕ → ℝ, (∀ n, s₀ + 1 ≤ σ n) → Tendsto σ atTop atTop →
      TendstoCInftyLocOn (fun n (q : WW) => a (q.1 + σ n, q.2)) g (OO c))
    {f : ℝ × ℝ → F} (hf : ∀ s > s₀, ∀ t, f (s, t) = a (s, t, 0) - g (0, t, 0))
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) : TendstoZeroCInfty f := by
  have hg' : ContDiffOn ℝ ∞ g (OO c) := hg.mono (prod_mono (subset_univ _) subset_rfl)
  refine zeroC f s₀ ?_ hp fun σ hσ hσt => ?_
  · have k1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => a (p.1, p.2, 0) - g (p.1, p.2, 0)) (Ioi s₀ ×ˢ univ) :=
      (ha.comp contDiff_zs.contDiffOn fun p hp => ⟨hp.1, trivial, mem_ball_self hc⟩).sub
        (hg.comp contDiff_zs.contDiffOn fun p _ => ⟨trivial, trivial, mem_ball_self hc⟩)
    exact k1.congr fun p hp => by rw [hs, ← hf p.1 hp.1 p.2]
  · have hO : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hm : MapsTo (fun p : ℝ × ℝ => ((p.1, p.2, 0) : WW)) (Ioo (-1) 1 ×ˢ univ) (OO c) :=
      fun _ hp => ⟨hp.1, trivial, mem_ball_self hc⟩
    have hk : ∀ n, ContDiffOn ℝ ∞ (fun q : WW => a (q.1 + σ n, q.2)) (OO c) := fun n =>
      ha.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))
    have k1 := slice hc hk hg' (h σ hσ hσt)
    have k2 := loc_sub hO (fun n => (hk n).comp contDiff_zs.contDiffOn hm) (hg'.comp contDiff_zs.contDiffOn hm) k1
    refine loc_congr hO k2 (fun n p hp => ?_) (fun _ _ => rfl)
    show f (p.1 + σ n, p.2) = a (p.1 + σ n, p.2, 0) - g (p.1, p.2, 0)
    rw [hf _ (by have := hp.1.1; have := hσ n; linarith), hs p.1]

end FRL

end

open FRL

private theorem exists_tendstoZeroCInfty_crCoeff_graphChart_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (c₀ : ℝ) (y : ℝ × ℂ → V 1) (X : ℝ × ℂ → ℝ × ℂ) (Einf : ℝ → ℂ →L[ℝ] ℂ),
      (ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c) ∧
        (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
        (∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) ∧ (∀ t : ℝ, X (t, 0) = (1, 0)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b)))) ∧
        ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) ∧
      ContDiff ℝ ∞ Einf ∧ Function.Periodic Einf 1 ∧
      (∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) := by
  obtain ⟨hc, R, hR, hΦs, hΦb, hΦ0, -, hpun⟩ := hΦ
  obtain ⟨T, Ψ, hT, hΨ, hΨp, hin, hch⟩ := hpun w₀ hw₀
  obtain ⟨s₀, hs₀⟩ := cyl_region hΓ hw₀
  have hbR : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  have hO1 : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hOR : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hreg : ∀ q ∈ Dom s₀ c, ContDiffAt ℝ ∞ Φ (ka w₀ q) ∧ Φ (ka w₀ q) ≠ 0 ∧
      Function.Bijective (fderiv ℝ Φ (ka w₀ q)) := fun q hq => by
    have h1 := hs₀ q.1 hq.1 q.2.1
    have h2 : cylEndAt w₀ q.1 q.2.1 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := ⟨hbR h1.1, h1.2⟩
    exact ⟨hΦs.contDiffAt ((hOR.prod isOpen_ball).mem_nhds ⟨h2, hq.2.2⟩), hΦb _ h2 _ hq.2.2⟩
  have hcl : ∀ s > s₀, ∀ t, cylEndAt w₀ s t ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun s hs t =>
    ⟨ball_subset_closedBall (hs₀ s hs t).1, (hs₀ s hs t).2⟩
  have hev : ∀ s > s₀, ∀ t, (fun z' => Φ (z', 0)) =ᶠ[𝓝 (cylEndAt w₀ s t)] u₀ := fun s hs t => by
    filter_upwards [hO1.mem_nhds (hs₀ s hs t)] with z hz using hΦ0 z ⟨ball_subset_closedBall hz.1, hz.2⟩
  have hhol : ∀ s > s₀, ∀ t, JHolomorphic.dbarJ (Jtilde H J) u₀ (cylEndAt w₀ s t) = 0 := fun s hs t =>
    (hu₀ _ (hs₀ s hs t)).2
  have hch' : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => Gc H Φ w₀ q - Gm T Ψ q) (s, t, b)‖ < ε := hch
  have hpt := fun (t : ℝ) (b : ℂ) (hb : b ∈ ball (0 : ℂ) c) => chart_pt hch' t hb
  have h0c : (0 : ℂ) ∈ ball (0 : ℂ) c := mem_ball_self hc
  have hS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (Ψ (t, b)).2 = 1 := fun t b hb =>
    lim_S hH hJ (fun q hq => (hreg q hq).2.1) t hb (hpt t b hb)
  have hi : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, Function.Injective (fderiv ℝ (Gm T Ψ) (0, t, b)) :=
    fun t b hb => hin t b (ball_subset_closedBall hb)
  obtain ⟨hTQ, c₀, hy0⟩ := pin (fun s hs t => hΦ0 _ (hcl s hs t)) (fun t => hpt t 0 h0c) Q hend
  have hconv := conv hH hJ hreg hΨ hS hi hch'
  have hFF := contDiffOn_FF hH hJ hreg
  have hFI := contDiffOn_FI (J := J) hΨ hH hS hi hJ
  have hFIO : ContDiffOn ℝ ∞ (FI H J T Ψ) (OO c) := hFI.mono (prod_mono (subset_univ _) subset_rfl)
  have hU : IsOpen (univ ×ˢ (univ ×ˢ ball 0 c) : Set WW) := isOpen_univ.prod (isOpen_univ.prod isOpen_ball)
  have hcp : ∀ s t, cylEndAt w₀ s (t + 1) = cylEndAt w₀ s t := fun s t => by
    rw [cyl_eq, cyl_eq]
    congr 1
    rw [show (-(2 * π) * (s + ((t + 1 : ℝ) : ℂ) * Complex.I) : ℂ) =
      -(2 * π) * (s + t * Complex.I) - 2 * π * Complex.I by push_cast; ring, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  -- the vector field and the structure in the limit
  set X : ℝ × ℂ → ℝ × ℂ := fun p => (FI H J T Ψ (0, p) (1, 0, 0)).2 with hXdef
  set Einf : ℝ → ℂ →L[ℝ] ℂ := fun t => LE (FI H J T Ψ (0, t, 0)) with hEdef
  have hXp : ∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b) := fun t b => by
    simp only [hXdef, FI_per hΨp]
  have hEp : Function.Periodic Einf 1 := fun t => by simp only [hEdef, FI_per hΨp]
  have hXs : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) c) :=
    ((hFI.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨trivial, hp⟩).clm_apply
      contDiffOn_const).snd
  have hE' : ∀ s > s₀, ∀ t, E (cylEndAt w₀ s t) = LE (FF H J Φ w₀ (s, t, 0)) := fun s hs t => by
    ext1 v
    rw [LE_apply, E_eq hH hJ hc hreg hs t v]
    exact hE _ (hcl s hs t) v
  have hElim : TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) := by
    refine zero_of_shift (a := fun q => LE (FF H J Φ w₀ q)) (g := fun q => LE (FI H J T Ψ q)) hc
      (LE.contDiff.comp_contDiffOn hFF) (LE.contDiff.comp_contDiffOn hFI) (fun s t => by simp only [FI_shift s (t, 0)])
      (fun σ hσ hσt => loc_clm LE (isOpen_OO c)
        (fun n => hFF.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))) hFIO (hconv σ hσ hσt))
      (fun s hs t => ?_) (fun s t => ?_)
    · show E (cylEndAt w₀ s t) - _ = _
      rw [hE' s hs]
    · show E (cylEndAt w₀ s (t + 1)) - Einf (t + 1) = E (cylEndAt w₀ s t) - Einf t
      rw [hcp, hEp]
  have hEt : ∀ t, Tendsto (fun s : ℝ => E (cylEndAt w₀ s t)) atTop (𝓝 (Einf t)) := fun t => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, h⟩ := hElim.2 0 (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop S] with s hs
    have h1 := h s hs t
    rw [norm_iteratedFDeriv_zero] at h1
    rw [dist_eq_norm]; linarith
  have hsq : ∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ := fun t => by
    obtain ⟨-, R', hR', -, -, hsqE⟩ := hEB
    have hcc : Continuous fun A : ℂ →L[ℝ] ℂ => A.comp A := continuous_id.clm_comp continuous_id
    refine tendsto_nhds_unique ((hcc.tendsto (Einf t)).comp (hEt t)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop s₀] with s hs
    exact (hsqE _ ⟨ball_subset_ball hR'.le (hs₀ s hs t).1, (hs₀ s hs t).2⟩).1.symm
  have hX0 : ∀ t : ℝ, X (t, 0) = (1, 0) := fun t => by
    have h1 := loc_pt (hconv (fun n => s₀ + 1 + n) (fun n => by simp)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
      (x := (0, t, 0)) ⟨by simp, trivial, h0c⟩
    have h2 := ((ContinuousLinearMap.apply ℝ WW ((1, 0, 0) : WW)).continuous.tendsto _).comp h1
    have h3 : FI H J T Ψ (0, t, 0) (1, 0, 0) = (0, 1, 0) := by
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
      have hs : s₀ < 0 + (s₀ + 1 + n) := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
      exact (FF_one hH hJ hc hreg hs (hev _ hs t) (hhol _ hs t)).symm
    simp only [hXdef, h3]
  -- the zeroth order coefficient
  have hXB : ∀ t : ℝ, (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) =
      fderiv ℝ (fun b : ℂ => (X (t, b)).2) 0 := fun t => by
    have h1 : HasFDerivAt X (fderiv ℝ X (t, 0)) (t, 0) := ((hXs.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, h0c⟩)).differentiableAt (by simp)).hasFDerivAt
    exact ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (0 : ℂ)
      (h1.comp (0 : ℂ) (hasFDerivAt_prodMk_right t (0 : ℂ)))).fderiv.symm
  have hgF : ContDiffOn ℝ ∞ (fun q => LB (FF H J Φ w₀ q)) (Dom s₀ c) := LB.contDiff.comp_contDiffOn hFF
  have hgI : ContDiffOn ℝ ∞ (fun q => LB (FI H J T Ψ q)) (univ ×ˢ (univ ×ˢ ball 0 c)) :=
    LB.contDiff.comp_contDiffOn hFI
  have hgIO : ContDiffOn ℝ ∞ (fun q => LB (FI H J T Ψ q)) (OO c) := LB.contDiff.comp_contDiffOn hFIO
  have hRI : ∀ s t, LR (fderiv ℝ (fun q => LB (FI H J T Ψ q)) (s, t, 0)) =
      fderiv ℝ (fun b : ℂ => (X (t, b)).2) 0 := fun s t => by
    rw [LR_fderiv ((hgI.contDiffAt (hU.mem_nhds ⟨trivial, trivial, h0c⟩)).differentiableAt (by simp))]
    simp only [FI_shift s, LB_apply, hXdef]
  have hBlim : TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
      (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) := by
    refine zero_of_shift (a := fun q => LR (fderiv ℝ (fun q => LB (FF H J Φ w₀ q)) q))
      (g := fun q => LR (fderiv ℝ (fun q => LB (FI H J T Ψ q)) q)) hc
      (LR.contDiff.comp_contDiffOn (hgF.fderiv_of_isOpen (isOpen_Dom _ _) (by simp)))
      (LR.contDiff.comp_contDiffOn (hgI.fderiv_of_isOpen hU (by simp)))
      (fun s t => by rw [hRI, hRI]) (fun σ hσ hσt => ?_) (fun s hs t => ?_) (fun s t => ?_)
    · have hk : ∀ n, ContDiffOn ℝ ∞ (fun q : WW => FF H J Φ w₀ (q.1 + σ n, q.2)) (OO c) := fun n =>
        hFF.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))
      have hk' := fun n => LB.contDiff.comp_contDiffOn (hk n)
      have k1 := loc_clm LB (isOpen_OO c) hk hFIO (hconv σ hσ hσt)
      have k2 := loc_fderiv (isOpen_OO c) hk' hgIO k1
      have k3 := loc_clm LR (isOpen_OO c) (fun n => (hk' n).fderiv_of_isOpen (isOpen_OO c) (by simp))
        (hgIO.fderiv_of_isOpen (isOpen_OO c) (by simp)) k2
      refine loc_congr (isOpen_OO c) k3 (fun n q _ => ?_) (fun _ _ => rfl)
      have e : ∀ q : WW, q + (σ n, 0) = (q.1 + σ n, q.2) := fun q => Prod.ext rfl (by simp)
      have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => LB (FF H J Φ w₀ q)) (x := q) (σ n, 0)
      simp only [e] at h1
      exact congrArg LR h1.symm
    · show cylCRCoeff E B w₀ (s, t) - _ = _
      rw [hRI, hXB, LR_fderiv ((hgF.contDiffAt ((isOpen_Dom _ _).mem_nhds
        (show ((s, t, 0) : WW) ∈ Dom s₀ c from ⟨hs, trivial, h0c⟩))).differentiableAt (by simp)),
        ← B_eq hH hJ hc hreg hs (hev s hs t) (hhol s hs t) (hE _ (hcl s hs t)) (hB _ (hcl s hs t))]
      rfl
    · show cylCRCoeff E B w₀ (s, t + 1) - _ = cylCRCoeff E B w₀ (s, t) - _
      rw [hXB, hXB]
      simp only [hXp, cylCRCoeff, hcp]
  refine ⟨c₀, fun p => (Ψ p).2, X, Einf, ⟨hΨ.snd.contDiffOn, hXs, fun t b => by simp only [hΨp], hXp, hS, hy0,
    hX0, fun t b hb => ?_, fun t => ?_⟩, ?_, hEp, hsq, hElim, hBlim⟩
  · rw [← hTQ]; exact FI_one (J := J) hΨ hH hS hi (0, t, b) hb
  · rw [injective_iff_map_eq_zero]
    intro v hv
    rw [dy hΨ] at hv
    have h1 := (injective_iff_map_eq_zero _).1 (hi t 0 h0c) (((fderiv ℝ Ψ (t, 0) v).1 / T, v) : WW) (by
      rw [hasF_Gm hΨ]
      refine Prod.ext ?_ ?_
      · show -(T * ((fderiv ℝ Ψ (t, 0) v).1 / T)) + (fderiv ℝ Ψ (t, 0) v).1 = 0
        field_simp; ring
      · show (0 : V 1) + (fderiv ℝ Ψ (t, 0) v).2 = 0
        rw [hv, zero_add])
    exact congrArg Prod.snd h1
  · refine LE.contDiff.comp (contDiffOn_univ.1 ?_)
    exact hFI.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun t _ => ⟨trivial, trivial, h0c⟩

end FiniteEnergyPlane

/-! # Limits of a graph chart at a puncture, with the limit structure on the fibre -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRL
open JHolomorphic

private lemma lio (x : V 1) (r : ℝ) (u w : V 1) : liouville x (r • u + w) = r * liouville x u + liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ k, j0 x k * (r * u k + w k) = r * ∑ k, j0 x k * u k + ∑ k, j0 x k * w k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
include hH

private lemma pi_add_reeb {x : V 1} (hx : H x = 1) (a T : ℝ) (v : V 1) :
    piXi H x (a • -(T • reeb H x) + v) = piXi H x v := by
  have h1 : a • -(T • reeb H x) + v = (-(a * T)) • reeb H x + v := by module
  rw [h1, piXi, piXi, lio, (reeb_spec H hH x hx).2.1]
  module

private lemma pi_in {x : V 1} (hx : H x = 1) {v : V 1} (hv : fderiv ℝ H x v = 0) : IsInXi H x (piXi H x v) := by
  have h := reeb_spec H hH x hx
  constructor
  · have e : piXi H x v = (-liouville x v) • reeb H x + v := by rw [piXi]; module
    rw [e, lio, h.2.1]; ring
  · rw [piXi, map_sub, map_smul, hv, h.2.2.1]; simp

/-- On vectors tangent to `S`, the fibre component of `J̃`. -/
private lemma th_pi {J : V 1 → V 1 →L[ℝ] V 1} {x : V 1} (hx : H x = 1) {p p' : RV}
    (hp : fderiv ℝ H x p.2 = 0) (hp' : fderiv ℝ H x p'.2 = 0)
    (h : th x p' = Jtilde H J x (th x p)) (hJξ : IsInXi H x (J x (piXi H x p.2))) :
    J x (piXi H x p.2) = piXi H x p'.2 := by
  have h3 := jtilde_apply_radial_reeb_xi H hH J x (ne0 hH hx)
  have h4 := frm_scale_one H hH x hx
  rw [h4.1, h4.2, inv_one, one_smul] at h3
  have hR := reeb_spec H hH x hx
  have e : th x p = p.1 • ((2 : ℝ) • x) + liouville x p.2 • reeb H x + piXi H x p.2 := by
    rw [th_apply, piXi]; module
  rw [e, map_add, map_add, map_smul _ p.1, map_smul _ (liouville x p.2), h3.1, h3.2.1, h3.2.2 _ (pi_in hH hx hp), th_apply] at h
  have k1 := congrArg (fderiv ℝ H x) h
  simp only [map_add, map_smul, map_neg, hp', hR.2.2.1, hJξ.2, smul_eq_mul, mul_zero, add_zero, zero_add] at k1
  have k2 : p'.1 = -liouville x p.2 := by
    have : (2 * (p'.1 + liouville x p.2)) * fderiv ℝ H x x = 0 := by linear_combination k1
    have := (mul_eq_zero.1 this).resolve_right (hH.2.2 x hx).ne'
    linarith
  have k3 : p'.2 = p.1 • reeb H x + J x (piXi H x p.2) := by
    rw [k2] at h
    have : p'.2 = ((2 * -liouville x p.2) • x + p'.2) - (2 * -liouville x p.2) • x := by abel
    rw [this, h]; module
  rw [k3]
  show _ = p.1 • reeb H x + J x (piXi H x p.2) - liouville x (p.1 • reeb H x + J x (piXi H x p.2)) • reeb H x
  rw [lio, hR.2.1, hJξ.1]; module

private lemma FI_xi {T : ℝ} {Ψ : ℝ × ℂ → RV} (hΨ : ContDiff ℝ ∞ Ψ) {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J)
    {c : ℝ} (hS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (Ψ (t, b)).2 = 1)
    (hi : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, Function.Injective (fderiv ℝ (Gm T Ψ) (0, t, b)))
    (q : WW) (hq : q.2.2 ∈ ball (0 : ℂ) c) (v : WW) :
    J (Ψ q.2).2 (piXi H (Ψ q.2).2 (fderiv ℝ (fun p => (Ψ p).2) q.2 v.2)) =
      piXi H (Ψ q.2).2 (fderiv ℝ (fun p => (Ψ p).2) q.2 (FI H J T Ψ q v).2) := by
  have hx : H (Ψ q.2).2 = 1 := hS q.2.1 q.2.2 hq
  have h1 := KK_spec (K := Jtilde H J) (bij_lim (T := T) hΨ hH hS hi q hq) v
  have e : FI H J T Ψ q = KK (Jtilde H J) ((Ψ q.2).2, fderiv ℝ (Gm T Ψ) q) := by rw [FI, Gm_snd]
  rw [← e] at h1
  have t1 := tan (T := T) hΨ hH hS q hq v
  have h2 := th_pi (J := J) hH hx t1 (tan (T := T) hΨ hH hS q hq _) h1
    (hJ.2 _ hx _ _ (pi_in hH hx t1) (pi_in hH hx t1)).1
  have k : ∀ v : WW, (fderiv ℝ (Gm T Ψ) q v).2 = fderiv ℝ (fun p => (Ψ p).2) q.2 v.2 := fun v => by
    rw [hasF_Gm hΨ, Prod.snd_add, zero_add, dy hΨ]
  rwa [k, k] at h2

end FRL

end

open FRL

private theorem exists_limit_tube_crCoeff_graphChart_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (c₀ : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1) (X : ℝ × ℂ → ℝ × ℂ) (Einf : ℝ → ℂ →L[ℝ] ℂ),
      (ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c) ∧
        (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
        (∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) ∧ (∀ t : ℝ, X (t, 0) = (1, 0)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b)))) ∧
        ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) ∧
      (ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧
        ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
            ((-(Q.T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      (∀ (t : ℝ) (v : ℂ), J (y (t, 0)) (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, v))) =
        piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, Einf t v))) ∧
      ContDiff ℝ ∞ Einf ∧ Function.Periodic Einf 1 ∧
      (∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) := by
  obtain ⟨hc, R, hR, hΦs, hΦb, hΦ0, -, hpun⟩ := hΦ
  obtain ⟨T, Ψ, hT, hΨ, hΨp, hin, hch⟩ := hpun w₀ hw₀
  obtain ⟨s₀, hs₀⟩ := cyl_region hΓ hw₀
  have hbR : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  have hO1 : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hOR : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hreg : ∀ q ∈ Dom s₀ c, ContDiffAt ℝ ∞ Φ (ka w₀ q) ∧ Φ (ka w₀ q) ≠ 0 ∧
      Function.Bijective (fderiv ℝ Φ (ka w₀ q)) := fun q hq => by
    have h1 := hs₀ q.1 hq.1 q.2.1
    have h2 : cylEndAt w₀ q.1 q.2.1 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := ⟨hbR h1.1, h1.2⟩
    exact ⟨hΦs.contDiffAt ((hOR.prod isOpen_ball).mem_nhds ⟨h2, hq.2.2⟩), hΦb _ h2 _ hq.2.2⟩
  have hcl : ∀ s > s₀, ∀ t, cylEndAt w₀ s t ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun s hs t =>
    ⟨ball_subset_closedBall (hs₀ s hs t).1, (hs₀ s hs t).2⟩
  have hev : ∀ s > s₀, ∀ t, (fun z' => Φ (z', 0)) =ᶠ[𝓝 (cylEndAt w₀ s t)] u₀ := fun s hs t => by
    filter_upwards [hO1.mem_nhds (hs₀ s hs t)] with z hz using hΦ0 z ⟨ball_subset_closedBall hz.1, hz.2⟩
  have hhol : ∀ s > s₀, ∀ t, JHolomorphic.dbarJ (Jtilde H J) u₀ (cylEndAt w₀ s t) = 0 := fun s hs t =>
    (hu₀ _ (hs₀ s hs t)).2
  have hch' : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => Gc H Φ w₀ q - Gm T Ψ q) (s, t, b)‖ < ε := hch
  have hpt := fun (t : ℝ) (b : ℂ) (hb : b ∈ ball (0 : ℂ) c) => chart_pt hch' t hb
  have h0c : (0 : ℂ) ∈ ball (0 : ℂ) c := mem_ball_self hc
  have hS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (Ψ (t, b)).2 = 1 := fun t b hb =>
    lim_S hH hJ (fun q hq => (hreg q hq).2.1) t hb (hpt t b hb)
  have hi : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, Function.Injective (fderiv ℝ (Gm T Ψ) (0, t, b)) :=
    fun t b hb => hin t b (ball_subset_closedBall hb)
  obtain ⟨hTQ, c₀, hy0⟩ := pin (fun s hs t => hΦ0 _ (hcl s hs t)) (fun t => hpt t 0 h0c) Q hend
  have hconv := conv hH hJ hreg hΨ hS hi hch'
  have hFF := contDiffOn_FF hH hJ hreg
  have hFI := contDiffOn_FI (J := J) hΨ hH hS hi hJ
  have hFIO : ContDiffOn ℝ ∞ (FI H J T Ψ) (OO c) := hFI.mono (prod_mono (subset_univ _) subset_rfl)
  have hU : IsOpen (univ ×ˢ (univ ×ˢ ball 0 c) : Set WW) := isOpen_univ.prod (isOpen_univ.prod isOpen_ball)
  have hcp : ∀ s t, cylEndAt w₀ s (t + 1) = cylEndAt w₀ s t := fun s t => by
    rw [cyl_eq, cyl_eq]
    congr 1
    rw [show (-(2 * π) * (s + ((t + 1 : ℝ) : ℂ) * Complex.I) : ℂ) =
      -(2 * π) * (s + t * Complex.I) - 2 * π * Complex.I by push_cast; ring, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  -- the vector field and the structure in the limit
  set X : ℝ × ℂ → ℝ × ℂ := fun p => (FI H J T Ψ (0, p) (1, 0, 0)).2 with hXdef
  set Einf : ℝ → ℂ →L[ℝ] ℂ := fun t => LE (FI H J T Ψ (0, t, 0)) with hEdef
  have hXp : ∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b) := fun t b => by
    simp only [hXdef, FI_per hΨp]
  have hEp : Function.Periodic Einf 1 := fun t => by simp only [hEdef, FI_per hΨp]
  have hXs : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) c) :=
    ((hFI.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨trivial, hp⟩).clm_apply
      contDiffOn_const).snd
  have hE' : ∀ s > s₀, ∀ t, E (cylEndAt w₀ s t) = LE (FF H J Φ w₀ (s, t, 0)) := fun s hs t => by
    ext1 v
    rw [LE_apply, E_eq hH hJ hc hreg hs t v]
    exact hE _ (hcl s hs t) v
  have hElim : TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) := by
    refine zero_of_shift (a := fun q => LE (FF H J Φ w₀ q)) (g := fun q => LE (FI H J T Ψ q)) hc
      (LE.contDiff.comp_contDiffOn hFF) (LE.contDiff.comp_contDiffOn hFI) (fun s t => by simp only [FI_shift s (t, 0)])
      (fun σ hσ hσt => loc_clm LE (isOpen_OO c)
        (fun n => hFF.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))) hFIO (hconv σ hσ hσt))
      (fun s hs t => ?_) (fun s t => ?_)
    · show E (cylEndAt w₀ s t) - _ = _
      rw [hE' s hs]
    · show E (cylEndAt w₀ s (t + 1)) - Einf (t + 1) = E (cylEndAt w₀ s t) - Einf t
      rw [hcp, hEp]
  have hEt : ∀ t, Tendsto (fun s : ℝ => E (cylEndAt w₀ s t)) atTop (𝓝 (Einf t)) := fun t => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, h⟩ := hElim.2 0 (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop S] with s hs
    have h1 := h s hs t
    rw [norm_iteratedFDeriv_zero] at h1
    rw [dist_eq_norm]; linarith
  have hsq : ∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ := fun t => by
    obtain ⟨-, R', hR', -, -, hsqE⟩ := hEB
    have hcc : Continuous fun A : ℂ →L[ℝ] ℂ => A.comp A := continuous_id.clm_comp continuous_id
    refine tendsto_nhds_unique ((hcc.tendsto (Einf t)).comp (hEt t)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop s₀] with s hs
    exact (hsqE _ ⟨ball_subset_ball hR'.le (hs₀ s hs t).1, (hs₀ s hs t).2⟩).1.symm
  have hX0 : ∀ t : ℝ, X (t, 0) = (1, 0) := fun t => by
    have h1 := loc_pt (hconv (fun n => s₀ + 1 + n) (fun n => by simp)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
      (x := (0, t, 0)) ⟨by simp, trivial, h0c⟩
    have h2 := ((ContinuousLinearMap.apply ℝ WW ((1, 0, 0) : WW)).continuous.tendsto _).comp h1
    have h3 : FI H J T Ψ (0, t, 0) (1, 0, 0) = (0, 1, 0) := by
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
      have hs : s₀ < 0 + (s₀ + 1 + n) := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
      exact (FF_one hH hJ hc hreg hs (hev _ hs t) (hhol _ hs t)).symm
    simp only [hXdef, h3]
  -- the zeroth order coefficient
  have hXB : ∀ t : ℝ, (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) =
      fderiv ℝ (fun b : ℂ => (X (t, b)).2) 0 := fun t => by
    have h1 : HasFDerivAt X (fderiv ℝ X (t, 0)) (t, 0) := ((hXs.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, h0c⟩)).differentiableAt (by simp)).hasFDerivAt
    exact ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (0 : ℂ)
      (h1.comp (0 : ℂ) (hasFDerivAt_prodMk_right t (0 : ℂ)))).fderiv.symm
  have hgF : ContDiffOn ℝ ∞ (fun q => LB (FF H J Φ w₀ q)) (Dom s₀ c) := LB.contDiff.comp_contDiffOn hFF
  have hgI : ContDiffOn ℝ ∞ (fun q => LB (FI H J T Ψ q)) (univ ×ˢ (univ ×ˢ ball 0 c)) :=
    LB.contDiff.comp_contDiffOn hFI
  have hgIO : ContDiffOn ℝ ∞ (fun q => LB (FI H J T Ψ q)) (OO c) := LB.contDiff.comp_contDiffOn hFIO
  have hRI : ∀ s t, LR (fderiv ℝ (fun q => LB (FI H J T Ψ q)) (s, t, 0)) =
      fderiv ℝ (fun b : ℂ => (X (t, b)).2) 0 := fun s t => by
    rw [LR_fderiv ((hgI.contDiffAt (hU.mem_nhds ⟨trivial, trivial, h0c⟩)).differentiableAt (by simp))]
    simp only [FI_shift s, LB_apply, hXdef]
  have hBlim : TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
      (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) := by
    refine zero_of_shift (a := fun q => LR (fderiv ℝ (fun q => LB (FF H J Φ w₀ q)) q))
      (g := fun q => LR (fderiv ℝ (fun q => LB (FI H J T Ψ q)) q)) hc
      (LR.contDiff.comp_contDiffOn (hgF.fderiv_of_isOpen (isOpen_Dom _ _) (by simp)))
      (LR.contDiff.comp_contDiffOn (hgI.fderiv_of_isOpen hU (by simp)))
      (fun s t => by rw [hRI, hRI]) (fun σ hσ hσt => ?_) (fun s hs t => ?_) (fun s t => ?_)
    · have hk : ∀ n, ContDiffOn ℝ ∞ (fun q : WW => FF H J Φ w₀ (q.1 + σ n, q.2)) (OO c) := fun n =>
        hFF.comp (contDiff_shift _).contDiffOn (shift_maps (hσ n))
      have hk' := fun n => LB.contDiff.comp_contDiffOn (hk n)
      have k1 := loc_clm LB (isOpen_OO c) hk hFIO (hconv σ hσ hσt)
      have k2 := loc_fderiv (isOpen_OO c) hk' hgIO k1
      have k3 := loc_clm LR (isOpen_OO c) (fun n => (hk' n).fderiv_of_isOpen (isOpen_OO c) (by simp))
        (hgIO.fderiv_of_isOpen (isOpen_OO c) (by simp)) k2
      refine loc_congr (isOpen_OO c) k3 (fun n q _ => ?_) (fun _ _ => rfl)
      have e : ∀ q : WW, q + (σ n, 0) = (q.1 + σ n, q.2) := fun q => Prod.ext rfl (by simp)
      have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => LB (FF H J Φ w₀ q)) (x := q) (σ n, 0)
      simp only [e] at h1
      exact congrArg LR h1.symm
    · show cylCRCoeff E B w₀ (s, t) - _ = _
      rw [hRI, hXB, LR_fderiv ((hgF.contDiffAt ((isOpen_Dom _ _).mem_nhds
        (show ((s, t, 0) : WW) ∈ Dom s₀ c from ⟨hs, trivial, h0c⟩))).differentiableAt (by simp)),
        ← B_eq hH hJ hc hreg hs (hev s hs t) (hhol s hs t) (hE _ (hcl s hs t)) (hB _ (hcl s hs t))]
      rfl
    · show cylCRCoeff E B w₀ (s, t + 1) - _ = cylCRCoeff E B w₀ (s, t) - _
      rw [hXB, hXB]
      simp only [hXp, cylCRCoeff, hcp]
  refine ⟨c₀, fun p => (Ψ p).1, fun p => (Ψ p).2, X, Einf, ⟨hΨ.snd.contDiffOn, hXs, fun t b => by simp only [hΨp], hXp, hS, hy0,
    hX0, fun t b hb => ?_, fun t => ?_⟩, ⟨hΨ.fst.contDiffOn, fun t b => by simp only [hΨp], ?_⟩, fun t v => ?_, ?_, hEp, hsq, hElim, hBlim⟩
  · rw [← hTQ]; exact FI_one (J := J) hΨ hH hS hi (0, t, b) hb
  · rw [injective_iff_map_eq_zero]
    intro v hv
    rw [dy hΨ] at hv
    have h1 := (injective_iff_map_eq_zero _).1 (hi t 0 h0c) (((fderiv ℝ Ψ (t, 0) v).1 / T, v) : WW) (by
      rw [hasF_Gm hΨ]
      refine Prod.ext ?_ ?_
      · show -(T * ((fderiv ℝ Ψ (t, 0) v).1 / T)) + (fderiv ℝ Ψ (t, 0) v).1 = 0
        field_simp; ring
      · show (0 : V 1) + (fderiv ℝ Ψ (t, 0) v).2 = 0
        rw [hv, zero_add])
    exact congrArg Prod.snd h1
  · intro k ε hε
    obtain ⟨S, hS'⟩ := hch k ε hε
    refine ⟨S, fun s hs t b hb => ?_⟩
    have h := hS' s hs t b hb
    have e : (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
        ((-(Q.T * q.1) + (Ψ (q.2.1, q.2.2)).1, (Ψ (q.2.1, q.2.2)).2) : ℝ × V 1)) =
        fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
          (((-(T * q.1), (0 : V 1)) + Ψ (q.2.1, q.2.2) : ℝ × V 1)) := by
      ext1 q; rw [hTQ]; congr 1; exact Prod.ext rfl (zero_add _).symm
    rw [e]; exact h
  · have hx : H (Ψ (t, 0)).2 = 1 := hS t 0 h0c
    have k1 := FI_xi hH hΨ hJ hS hi (0, t, 0) h0c (0, 0, v)
    have k2 : (FI H J T Ψ (0, t, 0) (0, 0, v)).2 = ((FI H J T Ψ (0, t, 0) (0, 0, v)).2.1 • ((1 : ℝ), (0 : ℂ))) +
        (0, Einf t v) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp [hEdef, LE_apply]
    have k3 : fderiv ℝ (fun p => (Ψ p).2) (t, 0) (1, 0) = -(Q.T • reeb H (Ψ (t, 0)).2) := by
      have := FI_one (J := J) hΨ hH hS hi (0, t, 0) h0c
      rw [← hTQ, ← this, ← hX0 t]
    refine k1.trans ?_
    show piXi H (Ψ (t, 0)).2 (fderiv ℝ (fun p => (Ψ p).2) (t, 0) (FI H J T Ψ (0, t, 0) (0, 0, v)).2) = _
    rw [k2, map_add, map_smul, k3, pi_add_reeb hH hx]
  · refine LE.contDiff.comp (contDiffOn_univ.1 ?_)
    exact hFI.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun t _ => ⟨trivial, trivial, h0c⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (c₀ : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1) (X : ℝ × ℂ → ℝ × ℂ) (Einf : ℝ → ℂ →L[ℝ] ℂ),
      (ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c) ∧
        (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
        (∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) ∧ (∀ t : ℝ, X (t, 0) = (1, 0)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b)))) ∧
        ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) ∧
      (ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧
        ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
            ((-(Q.T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      (∀ (t : ℝ) (v : ℂ), J (y (t, 0)) (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, v))) =
        piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, Einf t v))) ∧
      ContDiff ℝ ∞ Einf ∧ Function.Periodic Einf 1 ∧
      (∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) :=
  exists_limit_tube_crCoeff_graphChart_aux H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ σ E B hEB hE hB w₀ hw₀ Q hend

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- **Limits at a puncture of a graph chart and of the coefficients of its linearized operator.** Let `Φ` be a graph chart
around the `J̃`-holomorphic punctured disk `(Γ₀, u₀)`, and `E, B` smooth coefficients which on the closed unit disk minus `Γ₀` are
the fibre part of `Φ^* J̃` at `b = 0` and the fibre derivative at `b = 0` of the fibre component of `(Φ^* J̃)(1, 0)`. If `u₀` is
negatively asymptotic at `w₀ ∈ Γ₀` to the periodic Reeb orbit `Q = (x, T)`, there are
* a smooth family `y (t, b) ∈ S`, `|b| < c`, `1`-periodic in `t`, with `y (t, 0) = x (c₀ - T t)` and with injective derivative at
  `(t, 0)`, and a smooth `1`-periodic vector field `X` in `(t, b)` that `y` maps to `-T R`, `R` the Reeb field, `X (t, 0) = ∂ₜ`;
* a smooth `1`-periodic function `a (t, b)` such that `Φ` in the cylindrical end at `w₀` and in `ℝ × S` converges to
  `(-T s + a (t, b), y (t, b))` with all derivatives, uniformly in `t` and `b`, as `s → ∞`;
* a smooth `1`-periodic family `Einf t` of real-linear maps of `ℂ` with square `-1` that corresponds to `J` under
  `v ↦ π (∂_v y (t, 0))`,
such that along the cylindrical end at `w₀` the coefficient `E` converges in `C^∞` to `Einf t`, and `cylCRCoeff E B w₀` to the
derivative at `b = 0` of the `b`-component of `X (t, b)`. -/
theorem exists_limit_tube_crCoeff_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (c₀ : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1) (X : ℝ × ℂ → ℝ × ℂ) (Einf : ℝ → ℂ →L[ℝ] ℂ),
      (ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c) ∧
        (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
        (∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) ∧ (∀ t : ℝ, X (t, 0) = (1, 0)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b)))) ∧
        ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) ∧
      (ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧
        ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
            ((-(Q.T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      (∀ (t : ℝ) (v : ℂ), J (y (t, 0)) (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, v))) =
        piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, Einf t v))) ∧
      ContDiff ℝ ∞ Einf ∧ Function.Periodic Einf 1 ∧
      (∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) := by
  first
  | exact _root_.solution H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ σ E B hEB hE hB w₀ hw₀ Q hend
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
