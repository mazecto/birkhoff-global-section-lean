import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_GraphChart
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
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_comp_add
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_re_mul_add_im_mul
import Theorems.Thm_FiniteEnergyPlane_exists_jtilde_complex_frame
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_comp_of_hasLoopWind_ccwLoop
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_xiCoordC_fderiv_charField
import Theorems.Thm_FiniteEnergyPlane_continuousAt_xiCoordC
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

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

/-! # Elementary facts on winding numbers of loops -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

namespace GEOW

private lemma wind_rev {F : ℝ → ℂ} {m : ℤ} (h : HasLoopWind F m) :
    HasLoopWind (fun t => F (-t)) (-m) := by
  obtain ⟨h1, h2, h3, θ, h4, h5, h6⟩ := h
  have e : ∀ t, F (-t) = F (1 - t) := fun t => by rw [← h2 (-t)]; congr 1; ring
  refine ⟨h1.comp continuous_neg, fun t => ?_, fun t => h3 _, fun t => θ (1 - t), by fun_prop,
    fun t => ?_, ?_⟩
  · show F (-(t + 1)) = F (-t)
    rw [← h2 (-(t + 1))]; congr 1; ring
  · show F (-t) = (‖F (-t)‖ : ℂ) * Complex.exp ((θ (1 - t) : ℂ) * Complex.I)
    rw [e t]; exact h5 _
  · simp only [sub_self, sub_zero]
    push_cast; linarith

private lemma wind_refl {F : ℝ → ℂ} {m : ℤ} (h : HasLoopWind F m) (a : ℝ) :
    HasLoopWind (fun t => F (a - t)) (-m) := by
  have := hasLoopWind_comp_add (wind_rev h) (-a)
  convert this using 2 with t
  congr 1; ring

private lemma wind_const {z : ℂ} (hz : z ≠ 0) : HasLoopWind (fun _ => z) 0 :=
  ⟨continuous_const, fun _ => rfl, fun _ => hz, fun _ => Complex.arg z, continuous_const,
    fun _ => (Complex.norm_mul_exp_arg_mul_I z).symm, by simp⟩

private lemma wind_smul {g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k) {z : ℂ} (hz : z ≠ 0) :
    HasLoopWind (fun t => z * g t) k := by
  simpa using hasLoopWind_mul (wind_const hz) hg

private lemma wind_real {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k) (hf : Continuous f)
    (hp : Function.Periodic f 1) (h0 : ∀ t, f t ≠ 0) (h : ∀ t, ∃ r : ℝ, f t = r * g t) :
    HasLoopWind f k := by
  have key : ∀ t (r : ℝ), f t = r * g t → (starRingEnd ℂ (g t) * f t).re = r * Complex.normSq (g t) := by
    intro t r hr
    rw [hr, Complex.normSq_apply]; simp; ring
  have hc : Continuous fun t => (starRingEnd ℂ (g t) * f t).re :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp hg.1).mul hf)
  have hn : ∀ t, (starRingEnd ℂ (g t) * f t).re ≠ 0 := fun t => by
    obtain ⟨r, hr⟩ := h t
    rw [key t r hr]
    refine mul_ne_zero (fun h' => h0 t (by rw [hr, h']; simp)) ?_
    exact (Complex.normSq_pos.2 (hg.2.2.1 t)).ne'
  by_cases hs : 0 < (starRingEnd ℂ (g 0) * f 0).re
  · refine hasLoopWind_of_re_conj_mul_pos hg hf hp fun t => ?_
    by_contra h'
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 h'⟩ ⟨0, hs.le⟩
    exact hn x hx
  · refine hasLoopWind_of_re_conj_mul_pos (wind_smul hg (neg_ne_zero.2 one_ne_zero)) hf hp fun t => ?_
    have : (starRingEnd ℂ (-1 * g t) * f t).re = -(starRingEnd ℂ (g t) * f t).re := by
      simp
    rw [this, neg_pos]
    by_contra h'
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, not_lt.1 hs⟩ ⟨t, not_lt.1 h'⟩
    exact hn x hx

private lemma wind_close {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k) (hf : Continuous f)
    (hp : Function.Periodic f 1) (h : ∀ t, ‖f t - g t‖ < ‖g t‖) : HasLoopWind f k := by
  refine hasLoopWind_of_re_conj_mul_pos hg hf hp fun t => ?_
  have h1 : (starRingEnd ℂ (g t) * f t).re = ‖g t‖ ^ 2 + (starRingEnd ℂ (g t) * (f t - g t)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 := Complex.abs_re_le_norm (starRingEnd ℂ (g t) * (f t - g t))
  rw [norm_mul, Complex.norm_conj] at h2
  have h3 := norm_pos_iff.2 (hg.2.2.1 t)
  have h4 := mul_lt_mul_of_pos_left (h t) h3
  have h5 := (abs_le.1 h2).1
  rw [h1]; nlinarith

/-- A loop of real-linear isomorphisms of sign `σ`. -/
private lemma wind_frame {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {p q n : ℝ → ℂ} {d m : ℤ} (hp : HasLoopWind p m)
    (hq : Continuous q) (hqp : Function.Periodic q 1)
    (hpq : ∀ t, 0 < (σ : ℝ) * (starRingEnd ℂ (p t) * q t).im) (hn : HasLoopWind n d)
    (h : HasLoopWind (fun t => ((n t).re : ℂ) * p t + ((n t).im : ℂ) * q t) 0) : m = -(σ * d) := by
  rcases hσ with rfl | rfl
  · have := hasLoopWind_unique h (hasLoopWind_re_mul_add_im_mul hn hp hq hqp
      fun t => by simpa using hpq t)
    linarith
  · have h1 := hasLoopWind_re_mul_add_im_mul (q := fun t => -q t) (hasLoopWind_conj hn) hp hq.neg
      (fun t => by simp only [hqp t]) fun t => by simpa using hpq t
    have e : (fun t => (((starRingEnd ℂ (n t)).re : ℝ) : ℂ) * p t +
        (((starRingEnd ℂ (n t)).im : ℝ) : ℂ) * (fun t => -q t) t) =
        fun t => ((n t).re : ℂ) * p t + ((n t).im : ℂ) * q t := by
      ext t; simp
    rw [e] at h1
    have := hasLoopWind_unique h h1
    linarith

end GEOW

end FiniteEnergyPlane

/-! # The winding of the fibre direction of a graph chart -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace GEOG
open FRL GEOW

private lemma lio (x : V 1) (r : ℝ) (u w : V 1) : liouville x (r • u + w) = r * liouville x u + liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ k, j0 x k * (r * u k + w k) = r * ∑ k, j0 x k * u k + ∑ k, j0 x k * w k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

private lemma ccw_wind : HasLoopWind (ccwLoop 1) 1 := by
  refine ⟨by unfold ccwLoop; fun_prop, fun t => ?_, fun t => ?_, fun t => 2 * π * t, by fun_prop, fun t => ?_, ?_⟩
  · simp only [ccwLoop]
    rw [show (((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I) = ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp [ccwLoop, Complex.exp_ne_zero]
  · simp only [ccwLoop]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
  · simp

private lemma ccw_eq (w₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    w₀ + ccwLoop ρ t = cylEndAt w₀ (-Real.log ρ / (2 * π)) (-t) := by
  simp only [cylEndAt, cwLoop, ccwLoop]
  rw [show -(2 * π * (-Real.log ρ / (2 * π))) = Real.log ρ by field_simp, Real.exp_log hρ]
  congr 3
  push_cast; ring

private lemma cyl_ccw (w₀ : ℂ) (s t : ℝ) :
    cylEndAt w₀ s t - w₀ = (Real.exp (-(2 * π * s)) : ℂ) * ccwLoop 1 (-t) := by
  simp only [cylEndAt, cwLoop, ccwLoop]
  rw [add_sub_cancel_left]
  congr 1
  rw [Complex.ofReal_one, one_mul]
  congr 1
  push_cast; ring

/-- Differentiability of a continuous lift through an immersion. -/
private lemma lift_deriv {e : ℂ → V 1} (he : ContDiff ℝ ∞ e) {g : ℝ → ℂ} {s : ℝ} {W : V 1}
    (hi : Function.Injective (fderiv ℝ e (g s))) (hg : ContinuousAt g s)
    (hd : HasDerivAt (fun s => e (g s)) W s) : ∃ w, HasDerivAt g w s ∧ fderiv ℝ e (g s) w = W := by
  obtain ⟨L, hL⟩ := (fderiv ℝ e (g s)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  have hes : HasStrictFDerivAt e (fderiv ℝ e (g s)) (g s) :=
    he.contDiffAt.hasStrictFDerivAt (by simp)
  have h1 : HasStrictFDerivAt (fun z => L.toContinuousLinearMap (e z))
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (g s) := by
    have k := L.toContinuousLinearMap.hasStrictFDerivAt.comp (g s) hes
    have k2 : ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) =
        L.toContinuousLinearMap.comp (fderiv ℝ e (g s)) :=
      ContinuousLinearMap.ext fun v => (congrArg (fun M : ℂ →ₗ[ℝ] ℂ => M v) hL).symm
    rw [k2]; exact k
  have h2 := h1.eventually_left_inverse
  have h3 := h1.to_localInverse
  have h4 : HasDerivAt (fun s => L.toContinuousLinearMap (e (g s))) (L W) s :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
  have h5 := h3.hasFDerivAt.comp_hasDerivAt s h4
  have h6 : HasDerivAt g (L W) s := by
    refine (h5.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [hg.eventually h2] with r hr using hr.symm
  exact ⟨_, h6, (hes.hasFDerivAt.comp_hasDerivAt s h6).unique hd⟩

section
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
include hH

/-- The characteristic direction along a loop in the larger disk. -/
private lemma char_wind (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ ball (0 : ℂ) ρ)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    (∀ z ∈ ball (0 : ℂ) ρ, liouville (e z) (fderiv ℝ e z (charField e z)) = 0) ∧
    HasLoopWind (fun t => xiCoordC H (e (c t)) (fderiv ℝ e (c t) (charField e (c t)))) 1 := by
  have he' := he
  have hz₀' := hz₀
  obtain ⟨heC, hρ, hmap, -, hinj⟩ := he'
  obtain ⟨hz1, hzero, -⟩ := hz₀'
  have hVc := contDiff_charField e heC
  have hla : ∀ z ∈ ball (0 : ℂ) ρ, liouville (e z) (fderiv ℝ e z (charField e z)) = 0 := fun z _ => by
    have hv : charField e z = (charField e z).re • (1 : ℂ) + ((charField e z).im • Complex.I + 0) := by
      apply Complex.ext <;> simp
    have h0 : liouville (e z) 0 = 0 := by simp [liouville, omega0, dot]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_add, map_smul, map_zero, lio, lio, h0]
    simp only [charField, ds, dt]; ring
  refine ⟨hla, ?_⟩
  have htan : ∀ z ∈ ball (0 : ℂ) ρ, ∀ v, fderiv ℝ H (e z) (fderiv ℝ e z v) = 0 := fun z hz v => by
    have h1 := (hH.1.differentiable (by simp) (e z)).hasFDerivAt.comp z (heC.differentiable (by simp) z).hasFDerivAt
    have h2 : (H ∘ e) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx using hmap hx
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h1.unique ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq h2))
  obtain ⟨G, dG⟩ : ∃ G : ℂ → ℂ, G = fun z => xiCoordC H (e z) (fderiv ℝ e z (charField e z)) := ⟨_, rfl⟩
  have hGc : ContinuousOn G (ball (0 : ℂ) ρ \ {z₀}) := fun z hz => by
    rw [dG]
    exact (continuousAt_xiCoordC H hH heC.continuous.continuousAt
      (((heC.continuous_fderiv (by simp)).clm_apply hVc.continuous).continuousAt)
      (hmap hz.1)).continuousWithinAt
  have hG0 : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ z₀ → G z ≠ 0 := by
    intro z hz hzz h
    rw [dG] at h
    have := eq_xiCoordC_smul_xiFrame H hH (hmap hz) ⟨hla z hz, htan z hz _⟩
    simp only at h
    rw [h] at this
    simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero] at this
    exact hzz ((hzero z hz).1 (hinj z hz (this.trans (map_zero _).symm)))
  obtain ⟨τ, hτ, hτ1⟩ : ∃ τ > 0, closedBall z₀ τ ⊆ ball (0 : ℂ) 1 :=
    Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hz1)
  have hmem : ∀ t, z₀ + ccwLoop τ t ∈ closedBall z₀ τ := fun t => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ccwLoop, norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hτ]
  have hk := hasLoopWind_xiCoordC_fderiv_charField H hH e ρ he z₀ hz₀ (fun t => z₀ + ccwLoop τ t)
    (fun t => hτ1 (hmem t)) (by
      have := wind_smul ccw_wind (z := (τ : ℂ)) (by exact_mod_cast hτ.ne')
      convert this using 2 with t
      simp [ccwLoop])
  have := hasLoopWind_comp_of_hasLoopWind_ccwLoop G (ball 0 ρ) (convex_ball 0 ρ) z₀ τ hτ
    (sphere_subset_closedBall.trans (hτ1.trans (ball_subset_ball hρ.le))) hGc hG0 (by rw [dG]; exact hk) c hc hw
  rw [dG] at this; exact this
end

/-- Passing from the global frame to the complex frame. -/
private lemma wind_cx {s : ℝ → ℂ} (hs : Continuous s) (hsp : Function.Periodic s 1) (hs0 : ∀ t, 0 < (s t).im)
    {ζ : ℝ → ℂ} (hζ : Continuous ζ) (hζp : Function.Periodic ζ 1) {k : ℤ}
    (h : HasLoopWind (fun t => ((ζ t).re : ℂ) + ((ζ t).im : ℂ) * s t) k) : HasLoopWind ζ k := by
  obtain ⟨m, hm⟩ := exists_hasLoopWind ζ hζ hζp fun t h0 => h.2.2.1 t (by simp [h0])
  have h1 := hasLoopWind_re_mul_add_im_mul hm (wind_const one_ne_zero) hs hsp fun t => by simpa using hs0 t
  simp only [mul_one, add_zero] at h1
  rwa [hasLoopWind_unique h h1]

/-- The determinant of two vectors. -/
private def dd (p q : ℂ × ℂ) : ℂ := p.1 * q.2 - q.1 * p.2

private lemma dd_smul (ζ : ℂ) (p q : ℂ × ℂ) : dd (ζ • p) q = ζ * dd p q := by simp [dd]; ring

private lemma dd_zero {p q : ℂ × ℂ} (hp : p ≠ 0) (h : dd p q = 0) : ∃ ζ : ℂ, q = ζ • p := by
  have h' : p.1 * q.2 = q.1 * p.2 := sub_eq_zero.1 h
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    refine ⟨q.2 / p.2, Prod.ext ?_ ?_⟩
    · rw [h1, zero_mul] at h'
      simp [h1, (mul_eq_zero.1 h'.symm).resolve_right h2]
    · simp [h2]
  · refine ⟨q.1 / p.1, Prod.ext (by simp [h1]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linear_combination h'

private lemma cont_dd {X : Type*} [TopologicalSpace X] {f g : X → ℂ × ℂ} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => dd (f x) (g x)) s :=
  (hf.fst.mul hg.snd).sub (hg.fst.mul hf.snd)

end GEOG

end

open FRL GEOW GEOG in
set_option maxHeartbeats 1600000 in
private theorem sum_hasLoopWind_fibre_graphChart_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1)
    (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (κ : ℂ → ℤ)
    (hκ : ∀ w₀ ∈ Γ₀, ∃ (T : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1), 0 < T ∧
      ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧
      (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧
      (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
          ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      HasLoopWind (fun t => xiCoordC H (y (t, 0))
        (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)))) (κ w₀)) :
    ∑ w₀ ∈ Γ₀, κ w₀ = -(Γ₀.card : ℤ) := by
  obtain ⟨hΓ, -, -, hhol, -, γ, hγ, hγw⟩ := hu₀
  obtain ⟨hc, R, hR, hΦs, hΦb, hΦ0, -, -⟩ := hΦ
  obtain ⟨Fr, Ps, σ, -, hPs, hPF, hFP, hFJ, hσc, hσ0, hPS⟩ := exists_jtilde_complex_frame H hH J hJ
  have hJt := jtilde_isAlmostComplexOn H hH J hJ
  have h0c : (0 : ℂ) ∈ ball (0 : ℂ) c := mem_ball_self hc
  have hΩ : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hUΩ : closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ ball 0 R \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left (closedBall_subset_ball hR)
  have hΦa : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ContDiffAt ℝ ∞ Φ (z, 0) := fun z hz =>
    hΦs.contDiffAt ((hΩ.prod isOpen_ball).mem_nhds ⟨hz, h0c⟩)
  -- the frame at points of the symplectization
  have hPJ : ∀ x, x ≠ 0 → ∀ v, Ps x (Jtilde H J x v) = Complex.I • Ps x v := fun x hx v => by
    conv_lhs => rw [← hFP x hx v]
    rw [← hFJ x hx, hPF x hx]
  have hPi : ∀ x, x ≠ 0 → ∀ v, Ps x v = 0 → v = 0 := fun x hx v h => by
    rw [← hFP x hx v, h, map_zero]
  have hpr : ∀ y : V 1, y ≠ 0 → H (proj H y) = 1 ∧ y = Real.exp (2 * aCoord H y) • proj H y := hJt.2.2.2.1
  obtain ⟨P, dP⟩ : ∃ P : V 1 → V 1 →L[ℝ] ℂ × ℂ, P = fun y =>
    Real.exp (-(2 * aCoord H y)) • Ps (proj H y) := ⟨_, rfl⟩
  have hPv : ∀ y v, P y v = Real.exp (-(2 * aCoord H y)) • Ps (proj H y) v := fun y v => by rw [dP]; rfl
  have hPc : ContinuousOn P {y | y ≠ 0} := by
    rw [dP]
    refine ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hJt.2.2.1.continuousOn).neg))).smul
      (hPs.continuousOn.comp hJt.2.1.continuousOn fun y hy => ne0 hH (hpr y hy).1)
  have hPyi : ∀ y, y ≠ 0 → ∀ v, P y v = 0 → v = 0 := fun y hy v h => by
    rw [hPv] at h
    exact hPi _ (ne0 hH (hpr y hy).1) v ((smul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne')
  have hPyJ : ∀ y, y ≠ 0 → ∀ v, P y (Jtilde H J y v) = Complex.I • P y v := fun y hy v => by
    have h1 : Jtilde H J y = Jtilde H J (proj H y) := by
      conv_lhs => rw [(hpr y hy).2]
      exact jtilde_smul_of_pos H hH J _ (Real.exp_pos _)
    rw [hPv, hPv, h1, hPJ _ (ne0 hH (hpr y hy).1), smul_comm]
  have hPS1 : ∀ x, H x = 1 → ∀ v, P x v = Ps x v := fun x hx v => by
    have h := frm_scale_one H hH x hx
    rw [hPv, h.2, aCoord, h.1]; simp
  -- the chart along the zero section
  have hcD : ContinuousOn (fun z : ℂ => fderiv ℝ Φ (z, 0)) (ball 0 R \ (Γ₀ : Set ℂ)) := fun z hz =>
    (ContinuousAt.comp (g := fderiv ℝ Φ) (f := fun z : ℂ => (z, (0 : ℂ)))
      ((hΦa z hz).fderiv_right (m := ∞) (by simp)).continuousAt (by fun_prop)).continuousWithinAt
  have hcΦ : ContinuousOn (fun z : ℂ => Φ (z, 0)) (ball 0 R \ (Γ₀ : Set ℂ)) := fun z hz =>
    (ContinuousAt.comp (g := Φ) (f := fun z : ℂ => (z, (0 : ℂ)))
      (hΦa z hz).continuousAt (by fun_prop)).continuousWithinAt
  have hΦ1 : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), Φ (z, 0) ≠ 0 := fun z hz => (hΦb z hz 0 h0c).1
  have hIo : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      fderiv ℝ Φ (z, 0) (Complex.I, 0) = Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (1, 0)) := fun z hz => by
    have hzR := hUΩ ⟨ball_subset_closedBall hz.1, hz.2⟩
    have hO1 : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
    have hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 z] u₀ := by
      filter_upwards [hO1.mem_nhds hz] with x hx using hΦ0 x ⟨ball_subset_closedBall hx.1, hx.2⟩
    have hb := (hΦb z hzR 0 h0c)
    have h1 := cj_one Φ (Jtilde H J) u₀ z ((hΦa z hzR).differentiableAt (by simp)) hb.2 hev
      (hJt.1.2.2 _ (by rw [← hev.self_of_nhds]; exact hb.1)) (hhol z hz).2
    rw [← h1]; exact apply_inverse hb.2 _
  have hI : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      fderiv ℝ Φ (z, 0) (Complex.I, 0) = Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (1, 0)) := fun z hz => by
    have hzR := hUΩ hz
    have hN := hΩ.mem_nhds hzR
    have ht : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
      have : ContinuousAt (fun s : ℝ => (s : ℂ) * z) 1 := by fun_prop
      have h := this.tendsto
      simp only [Complex.ofReal_one, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hJc : ContinuousAt (fun z : ℂ => Jtilde H J (Φ (z, 0))) z :=
      ContinuousAt.comp (g := Jtilde H J) (hJt.1.2.1.contDiffAt (hJt.1.1.mem_nhds (hΦ1 z hzR))).continuousAt
        (hcΦ.continuousAt hN)
    have hDc := hcD.continuousAt hN
    refine tendsto_nhds_unique (((hDc.clm_apply continuousAt_const).tendsto).comp ht)
      ((((hJc.clm_apply (hDc.clm_apply continuousAt_const)).tendsto).comp ht).congr' ?_)
    have hpos : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [ht.eventually hN, hpos, self_mem_nhdsWithin] with s h1 h2 h3
    refine (hIo _ ⟨?_, h1.2⟩).symm
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz.1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
    have h3' : s < 1 := h3
    nlinarith [norm_nonneg z]
  obtain ⟨g₁, dg₁⟩ : ∃ g₁ : ℂ → ℂ × ℂ, g₁ = fun z => P (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (1, 0)) := ⟨_, rfl⟩
  obtain ⟨g₂, dg₂⟩ : ∃ g₂ : ℂ → ℂ × ℂ, g₂ = fun z => P (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, 1)) := ⟨_, rfl⟩
  have hPΦ : ContinuousOn (fun z : ℂ => P (Φ (z, 0))) (ball 0 R \ (Γ₀ : Set ℂ)) :=
    hPc.comp hcΦ fun z hz => hΦ1 z hz
  have hg₁c : ContinuousOn g₁ (ball 0 R \ (Γ₀ : Set ℂ)) := by
    rw [dg₁]; exact hPΦ.clm_apply (hcD.clm_apply continuousOn_const)
  have hg₂c : ContinuousOn g₂ (ball 0 R \ (Γ₀ : Set ℂ)) := by
    rw [dg₂]; exact hPΦ.clm_apply (hcD.clm_apply continuousOn_const)
  have hζ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ ζ : ℂ,
      P (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (ζ, 0)) = ζ • g₁ z := fun z hz ζ => by
    have e1 : ((ζ, 0) : ℂ × ℂ) = ζ.re • (1, 0) + ζ.im • (Complex.I, 0) :=
      Prod.ext (by apply Complex.ext <;> simp) (by simp)
    rw [e1, map_add, map_smul, map_smul, hI z hz, map_add, map_smul, map_smul, hPyJ _ (hΦ1 z (hUΩ hz)), dg₁]
    simp only
    generalize P (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (1, 0)) = p
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul] <;>
      conv_rhs => rw [← Complex.re_add_im ζ]
    all_goals ring
  obtain ⟨D, dD⟩ : ∃ D : ℂ → ℂ, D = fun z => dd (g₁ z) (g₂ z) := ⟨_, rfl⟩
  have hDc : ContinuousOn D (ball 0 R \ (Γ₀ : Set ℂ)) := by rw [dD]; exact cont_dd hg₁c hg₂c
  have hD0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), D z ≠ 0 := fun z hz h => by
    have hb := hΦb z (hUΩ hz) 0 h0c
    have hinj := (injective_iff_map_eq_zero _).1 hb.2.1
    rw [dD] at h
    have h1 : g₁ z ≠ 0 := fun h1 => by
      rw [dg₁] at h1
      have := hinj _ (hPyi _ hb.1 _ h1)
      exact one_ne_zero (congrArg Prod.fst this)
    obtain ⟨ζ, h2⟩ := dd_zero h1 h
    rw [← hζ z hz, dg₂] at h2
    have h3 := hPyi _ hb.1 (fderiv ℝ Φ (z, 0) (0, 1) - fderiv ℝ Φ (z, 0) (ζ, 0)) (by
      rw [map_sub]; exact sub_eq_zero.2 h2)
    rw [← map_sub] at h3
    have h4 := congrArg Prod.snd (hinj _ h3)
    simp at h4
  -- the punctures
  have hpun : ∀ w₀ ∈ Γ₀, ∃ r > (0 : ℝ), ∀ ϱ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => D (w₀ + ccwLoop ϱ t)) (-(κ w₀ + 1)) := by
    intro w₀ hw₀
    obtain ⟨T, a, y, hT, ha, hy, hap, hyp, hyS, hconv, hwκ⟩ := hκ w₀ hw₀
    obtain ⟨s₀, hs₀⟩ := cyl_region hΓ hw₀
    have hO : IsOpen (univ ×ˢ ball (0 : ℂ) c : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_ball
    have hm : ∀ t : ℝ, ((t, 0) : ℝ × ℂ) ∈ (univ ×ˢ ball (0 : ℂ) c : Set (ℝ × ℂ)) := fun t => ⟨trivial, h0c⟩
    have hac : ∀ t : ℝ, ContDiffAt ℝ ∞ a (t, 0) := fun t => ha.contDiffAt (hO.mem_nhds (hm t))
    have hyc : ∀ t : ℝ, ContDiffAt ℝ ∞ y (t, 0) := fun t => hy.contDiffAt (hO.mem_nhds (hm t))
    have hD1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℂ → F},
        (∀ t : ℝ, ContDiffAt ℝ ∞ f (t, 0)) → Continuous fun t : ℝ => fderiv ℝ f (t, 0) := fun hf =>
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℝ => (t, (0 : ℂ)))
        ((hf t).fderiv_right (m := ∞) (by simp)).continuousAt (by fun_prop)
    have hD1p : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℂ → F},
        (∀ (t : ℝ) (b : ℂ), f (t + 1, b) = f (t, b)) → ∀ t : ℝ, fderiv ℝ f (t + 1, 0) = fderiv ℝ f (t, 0) := by
      intro F _ _ f hf t
      have e1 : (fun q : ℝ × ℂ => f (q + (1, 0))) = f := by
        ext1 ⟨s, b⟩
        show f (s + 1, b + 0) = _
        rw [add_zero, hf]
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := ((t, 0) : ℝ × ℂ)) (1, 0)
      rw [e1] at h
      rw [h]; simp
    have hy0c : Continuous fun t : ℝ => y (t, 0) := continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := y) (f := fun t : ℝ => (t, (0 : ℂ))) (hyc t).continuousAt (by fun_prop)
    -- the model
    obtain ⟨AA, dAA⟩ : ∃ AA : ℝ → WW →L[ℝ] RV, AA = fun t =>
      (-(T • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) + (fderiv ℝ a (t, 0)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).prod
        ((fderiv ℝ y (t, 0)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) := ⟨_, rfl⟩
    have hAAv : ∀ t v, AA t v = (-(T * v.1) + fderiv ℝ a (t, 0) v.2, fderiv ℝ y (t, 0) v.2) := fun t v => by
      rw [dAA]; rfl
    have hAAc : Continuous AA := by
      rw [dAA]
      have h1 := (hD1 hac).clm_comp (continuous_const (y := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
      have h2 := (hD1 hyc).clm_comp (continuous_const (y := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
      have h3 : Continuous fun t : ℝ => (ContinuousLinearMap.inl ℝ ℝ (V 1)).comp
          (-(T • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) + (fderiv ℝ a (t, 0)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) +
          (ContinuousLinearMap.inr ℝ ℝ (V 1)).comp ((fderiv ℝ y (t, 0)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) :=
        (continuous_const.clm_comp (continuous_const.add h1)).add (continuous_const.clm_comp h2)
      refine h3.congr fun t => ContinuousLinearMap.ext fun v => ?_
      exact Prod.ext (add_zero _) (zero_add _)
    have hMo : ∀ s t : ℝ, HasFDerivAt (fun q : WW => ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : RV))
        (AA t) (s, t, 0) := fun s t => by
      have k1 : HasFDerivAt (fun q : WW => a q.2) _ (s, t, 0) :=
        HasFDerivAt.comp (g := a) (s, t, 0) ((hac t).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
      have k2 : HasFDerivAt (fun q : WW => y q.2) _ (s, t, 0) :=
        HasFDerivAt.comp (g := y) (s, t, 0) ((hyc t).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
      have k0 := (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).hasFDerivAt (x := (s, t, (0 : ℂ)))).const_mul T).neg
      rw [dAA]
      exact (k0.add k1).prodMk k2
    obtain ⟨K, dK⟩ : ∃ K : V 1 × (WW →L[ℝ] RV) → ℂ, K = fun p =>
      dd (Ps p.1 (th p.1 (p.2 (1, 0, 0)))) (Ps p.1 (th p.1 (p.2 (0, 0, 1)))) := ⟨_, rfl⟩
    have hKc : ∀ p : V 1 × (WW →L[ℝ] RV), p.1 ≠ 0 → ContinuousAt K p := fun p hp => by
      have k1 : ContinuousAt (fun p : V 1 × (WW →L[ℝ] RV) => Ps p.1) p :=
        ContinuousAt.comp (g := Ps) (hPs.contDiffAt (isOpen_ne.mem_nhds hp)).continuousAt continuousAt_fst
      have k2 : ContinuousAt (fun p : V 1 × (WW →L[ℝ] RV) => th p.1) p :=
        (contDiff_th.continuous.comp continuous_fst).continuousAt
      have k3 : ∀ v : WW, ContinuousAt (fun p : V 1 × (WW →L[ℝ] RV) => Ps p.1 (th p.1 (p.2 v))) p := fun v =>
        k1.clm_apply (k2.clm_apply (continuousAt_snd.clm_apply continuousAt_const))
      rw [dK]
      exact ((k3 _).fst.mul (k3 _).snd).sub ((k3 _).fst.mul (k3 _).snd)
    obtain ⟨Lm, dLm⟩ : ∃ Lm : ℝ → V 1 × (WW →L[ℝ] RV), Lm = fun t => (y (t, 0), AA t) := ⟨_, rfl⟩
    have hLc : Continuous Lm := by rw [dLm]; exact hy0c.prodMk hAAc
    have hLp : Function.Periodic Lm 1 := fun t => by simp only [dLm, dAA, hD1p hap, hD1p hyp, hyp]
    have hL0 : ∀ t, (Lm t).1 ≠ 0 := fun t => by rw [dLm]; exact ne0 hH (hyS t 0 h0c)
    -- the value of the model
    obtain ⟨ζ₂, dζ₂⟩ : ∃ ζ₂ : ℝ → ℂ, ζ₂ = fun t => (Ps (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1))).2 := ⟨_, rfl⟩
    have h2x : ∀ x, H x = 1 → Ps x ((2 : ℝ) • x) = (1, 0) := fun x hx => by
      have h3 := jtilde_apply_radial_reeb_xi H hH J x (ne0 hH hx)
      have h4 := frm_scale_one H hH x hx
      rw [h4.1, h4.2, inv_one, one_smul] at h3
      have hRs := reeb_spec H hH x hx
      obtain ⟨p1, p2⟩ := hPS x hx (reeb H x) hRs.2.2.1
      have p3 : piXi H x (reeb H x) = 0 := by rw [piXi, hRs.2.1, one_smul, sub_self]
      have p4 : xiCoordC H x 0 = 0 := by
        apply Complex.ext <;> simp [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.omega0, toR4]
      rw [p3, p4] at p2
      have p5 : (Ps x (reeb H x)).2 = 0 := by
        have i1 := congrArg Complex.im p2
        have i2 := congrArg Complex.re p2
        simp at i1 i2
        have i3 : (Ps x (reeb H x)).2.im = 0 := i1.resolve_right (hσ0 x hx).ne'
        rw [i3] at i2
        exact Complex.ext (by simpa using i2.symm) i3
      have p6 := hPJ x (ne0 hH hx) ((2 : ℝ) • x)
      rw [h3.1] at p6
      have p7 : Ps x ((2 : ℝ) • x) = -(Complex.I • Ps x (reeb H x)) := by
        rw [p6, smul_smul, Complex.I_mul_I]; simp
      rw [p7]
      refine Prod.ext ?_ ?_
      · simp [p1, hRs.2.1]
      · simp [p5]
    have hKL : ∀ t, K (Lm t) = (-T : ℂ) * ζ₂ t := fun t => by
      have hx := hyS t 0 h0c
      have k1 : th (y (t, 0)) (AA t (1, 0, 0)) = (-T) • ((2 : ℝ) • y (t, 0)) := by
        rw [hAAv, th_apply]
        have e0 : fderiv ℝ a (t, 0) (((1 : ℝ), (0 : ℝ), (0 : ℂ)) : WW).2 = 0 := map_zero (fderiv ℝ a (t, 0))
        have e1 : fderiv ℝ y (t, 0) (((1 : ℝ), (0 : ℝ), (0 : ℂ)) : WW).2 = 0 := map_zero (fderiv ℝ y (t, 0))
        rw [e0, e1]; module
      have k2 : th (y (t, 0)) (AA t (0, 0, 1)) = (fderiv ℝ a (t, 0) (0, 1)) • ((2 : ℝ) • y (t, 0)) +
          fderiv ℝ y (t, 0) (0, 1) := by
        rw [hAAv, th_apply]; simp only [mul_zero, neg_zero, zero_add]; module
      rw [dK, dLm]; simp only
      rw [k1, k2, (Ps (y (t, 0))).map_smul (-T), map_add, (Ps (y (t, 0))).map_smul (fderiv ℝ a (t, 0) (0, 1)), h2x _ hx, dζ₂]
      simp [dd]
    have hζ₂ : HasLoopWind ζ₂ (κ w₀) := by
      have hmS : ∀ t, y (t, 0) ∈ energySurface H := fun t => hyS t 0 h0c
      refine wind_cx (s := fun t => σ (y (t, 0))) (hσc.comp_continuous hy0c hmS) (fun t => by simp only [hyp])
        (fun t => hσ0 _ (hmS t)) ?_ (fun t => by simp only [dζ₂, hyp, hD1p hyp]) ?_
      · rw [dζ₂]
        have k1 : Continuous fun t : ℝ => Ps (y (t, 0)) := hPs.continuousOn.comp_continuous hy0c
          fun t => ne0 hH (hyS t 0 h0c)
        exact (k1.clm_apply ((hD1 hyc).clm_apply continuous_const)).snd
      · convert hwκ using 2 with t
        have ht : fderiv ℝ H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)) = 0 := by
          have h1 := (hH.1.differentiable (by simp) (y (t, 0))).hasFDerivAt.comp ((t, 0) : ℝ × ℂ)
            ((hyc t).differentiableAt (by simp)).hasFDerivAt
          have h2 : H ∘ y =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] fun _ => 1 := by
            filter_upwards [hO.mem_nhds (hm t)] with q hq using hyS q.1 q.2 hq.2
          exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L (0, 1))
            (h1.unique ((hasFDerivAt_const (1 : ℝ) ((t, 0) : ℝ × ℂ)).congr_of_eventuallyEq h2))
        rw [(hPS _ (hmS t) _ ht).2, dζ₂]
    have hKw : HasLoopWind (fun t => K (Lm t)) (κ w₀) := by
      simp only [hKL]
      exact wind_smul hζ₂ (neg_ne_zero.2 (by exact_mod_cast hT.ne'))
    -- closeness
    obtain ⟨m, hm0, hmK⟩ : ∃ m > 0, ∀ t, m ≤ ‖K (Lm t)‖ := by
      obtain ⟨t₁, -, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (nonempty_Icc.2 zero_le_one)
        hKw.1.norm.continuousOn
      refine ⟨_, norm_pos_iff.2 (hKw.2.2.1 t₁), fun t => ?_⟩
      obtain ⟨t', h2, h3⟩ := hKw.2.1.exists_mem_Ico₀ one_pos t
      rw [h3]; exact h1 (Ico_subset_Icc_self h2)
    have hcomp : IsCompact (range Lm) := by
      have h1 : range Lm = Lm '' Icc 0 1 := by
        refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨t, rfl⟩
        obtain ⟨t', h2, h3⟩ := hLp.exists_mem_Ico₀ one_pos t
        exact ⟨t', Ico_subset_Icc_self h2, h3.symm⟩
      rw [h1]; exact isCompact_Icc.image hLc
    have hun := hcomp.uniformContinuousAt_of_continuousAt K
      (by rintro _ ⟨t, rfl⟩; exact hKc _ (hL0 t)) (Metric.dist_mem_uniformity hm0)
    obtain ⟨ε, hε, hun⟩ := Metric.mem_uniformity_dist.1 hun
    obtain ⟨S₁, hS₁⟩ := hconv 0 ε hε
    obtain ⟨S₂, hS₂⟩ := hconv 1 ε hε
    have hreg : ∀ s > s₀, ∀ t : ℝ, cylEndAt w₀ s t ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun s hs t =>
      ⟨ball_subset_closedBall (hs₀ s hs t).1, (hs₀ s hs t).2⟩
    have hval : ∀ s > s₀, ∀ t : ℝ, K ((Gc H Φ w₀ (s, t, 0)).2, fderiv ℝ (Gc H Φ w₀) (s, t, 0)) =
        ((cylEndAt w₀ s t - w₀) * (-(2 * π))) * D (cylEndAt w₀ s t) := fun s hs t => by
      have hz := hreg s hs t
      have h1 := fun v => chart_deriv (q := (s, t, 0)) hH hJ (hΦa _ (hUΩ hz)) (hΦ1 _ (hUΩ hz)) v
      have h2 : ∀ v, Ps (Gc H Φ w₀ (s, t, 0)).2 (th (Gc H Φ w₀ (s, t, 0)).2 (fderiv ℝ (Gc H Φ w₀) (s, t, 0) v)) =
          P (Φ (cylEndAt w₀ s t, 0)) (fderiv ℝ Φ (cylEndAt w₀ s t, 0) (dk w₀ (s, t, 0) v)) := fun v => by
        refine Eq.symm ((congrArg _ (h1 v)).trans ?_)
        rw [hPv, map_smul, smul_smul]
        show (Real.exp (-(2 * aCoord H (Φ (cylEndAt w₀ s t, 0)))) *
          Real.exp (2 * aCoord H (Φ (cylEndAt w₀ s t, 0)))) • _ = _
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]; rfl
      rw [dK, dD]; simp only
      rw [h2, h2, dk_apply, dk_apply]
      have e1 : (cylEndAt w₀ s t - w₀) * (-(2 * π)) * (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) =
        (cylEndAt w₀ s t - w₀) * (-(2 * π)) := by simp
      have e2 : (cylEndAt w₀ s t - w₀) * (-(2 * π)) * (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by simp
      simp only [e1, e2]
      rw [hζ _ hz, dd_smul, dg₂]
    have hcylc : ∀ s : ℝ, Continuous fun t : ℝ => cylEndAt w₀ s t := fun s =>
      (contDiff_cylE w₀).continuous.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
    have hcp : ∀ s t, cylEndAt w₀ s (t + 1) = cylEndAt w₀ s t := fun s t => by
      have h1 := cyl_ccw w₀ s (t + 1)
      have h2 := cyl_ccw w₀ s t
      have h3 : ccwLoop 1 (-(t + 1)) = ccwLoop 1 (-t) := by
        rw [← ccw_wind.2.1 (-(t + 1))]; congr 1; ring
      rw [h3, ← h2] at h1
      exact sub_left_injective h1
    have hlarge : ∀ s, s₀ < s → S₁ ≤ s → S₂ ≤ s → HasLoopWind (fun t => D (cylEndAt w₀ s t)) (κ w₀ + 1) := by
      intro s hs hs1 hs2
      have hDl : Continuous fun t => D (cylEndAt w₀ s t) :=
        hDc.comp_continuous (hcylc s) fun t => hUΩ (hreg s hs t)
      have hDp : Function.Periodic (fun t => D (cylEndAt w₀ s t)) 1 := fun t => by simp only [hcp]
      have hζw : HasLoopWind (fun t => (cylEndAt w₀ s t - w₀) * (-(2 * π))) (-1) := by
        have := wind_smul (wind_rev ccw_wind) (z := (Real.exp (-(2 * π * s)) : ℂ) * (-(2 * π)))
          (mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne')
            (by exact_mod_cast neg_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'))
        convert this using 2 with t
        rw [cyl_ccw]; ring
      have hprod : HasLoopWind (fun t => ((cylEndAt w₀ s t - w₀) * (-(2 * π))) * D (cylEndAt w₀ s t)) (κ w₀) := by
        refine wind_close hKw (hζw.1.mul hDl) (fun t => by simp only [hcp]) fun t => ?_
        refine lt_of_lt_of_le ?_ (hmK t)
        rw [← hval s hs t, ← dist_eq_norm, dist_comm]
        refine hun (a := Lm t) ?_ ⟨t, rfl⟩
        have hGd : DifferentiableAt ℝ (Gc H Φ w₀) (s, t, 0) :=
          (contDiffAt_Gc hH (q := (s, t, 0)) (hΦa _ (hUΩ (hreg s hs t))) (hΦ1 _ (hUΩ (hreg s hs t)))).differentiableAt
            (by simp)
        have k1 := hS₁ s hs1 t 0 h0c
        have k2 := hS₂ s hs2 t 0 h0c
        rw [norm_iteratedFDeriv_zero] at k1
        rw [norm_iteratedFDeriv_one] at k2
        have k3 := (hGd.hasFDerivAt.sub (hMo s t)).fderiv
        have k4 : fderiv ℝ (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
          ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, 0) =
            fderiv ℝ (Gc H Φ w₀) (s, t, 0) - AA t := k3
        rw [k4] at k2
        rw [dist_comm, dLm, Prod.dist_eq]
        refine max_lt ?_ (by rw [dist_eq_norm]; exact k2)
        rw [dist_eq_norm]
        have k5 := norm_snd_le (Gc H Φ w₀ (s, t, 0) - ((-(T * s) + a (t, 0), y (t, 0)) : RV))
        exact lt_of_le_of_lt k5 k1
      obtain ⟨n, hn⟩ := exists_hasLoopWind _ hDl hDp fun t => hD0 _ (hreg s hs t)
      have := hasLoopWind_unique hprod (hasLoopWind_mul hζw hn)
      rwa [show κ w₀ + 1 = n by linarith]
    refine ⟨Real.exp (-(2 * π * max (s₀ + 1) (max S₁ S₂))), Real.exp_pos _, fun ϱ hϱ => ?_⟩
    have h1 : max (s₀ + 1) (max S₁ S₂) ≤ -Real.log ϱ / (2 * π) := by
      have := (Real.log_lt_iff_lt_exp hϱ.1).2 hϱ.2
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := hlarge (-Real.log ϱ / (2 * π)) (by linarith [le_max_left (s₀ + 1) (max S₁ S₂)])
      ((le_max_left _ _).trans ((le_max_right _ _).trans h1)) ((le_max_right _ _).trans ((le_max_right _ _).trans h1))
    convert wind_rev h2 using 2 with t
    rw [ccw_eq w₀ hϱ.1]
  have hsum := hasLoopWind_ccwLoop_eq_sum D Γ₀ 0 1 one_pos (fun p hp => hΓ hp) (hDc.mono hUΩ) hD0
    (fun w => -(κ w + 1)) hpun
  simp only [zero_add] at hsum
  -- the boundary
  have hbd : HasLoopWind (fun t => D (ccwLoop 1 t)) 0 := by
    obtain ⟨g, hgc, hg⟩ := hlift
    have hccU : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun t => by
      have hn : ‖ccwLoop 1 t‖ = 1 := by
        rw [ccwLoop, norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
      refine ⟨by simp [hn], fun h => ?_⟩
      have := hΓ h
      rw [mem_ball_zero_iff, hn] at this
      exact lt_irrefl _ this
    have hγe : ∀ t, Φ (ccwLoop 1 t, 0) = e (γ t) := fun t => by rw [hΦ0 _ (hccU t)]; exact (hγ t).2
    have hγc : Continuous γ := (hγw.1.add (continuous_const : Continuous fun _ : ℝ => z₀)).congr fun t => sub_add_cancel _ _
    have hγp : Function.Periodic γ 1 := fun t => by simpa using hγw.2.1 t
    have hg0 : ∀ t, g (t, 0) = γ t := fun t => by
      have h1 := hg t 0 (by simpa using hc)
      refine he.2.2.2.1 h1.1 (hγ t).1 ?_
      rw [← h1.2, ← hγe]; simp
    obtain ⟨hla, hchar⟩ := char_wind hH e ρ he z₀ hz₀ γ (fun t => (hγ t).1) hγw
    have hS : ∀ t, H (e (γ t)) = 1 := fun t => he.2.2.1 (hγ t).1
    have htan : ∀ t v, fderiv ℝ H (e (γ t)) (fderiv ℝ e (γ t) v) = 0 := fun t v => by
      have h1 := (hH.1.differentiable (by simp) (e (γ t))).hasFDerivAt.comp (γ t)
        (he.1.differentiable (by simp) (γ t)).hasFDerivAt
      have h2 : (H ∘ e) =ᶠ[𝓝 (γ t)] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds (hγ t).1] with x hx using he.2.2.1 hx
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
        (h1.unique ((hasFDerivAt_const (1 : ℝ) (γ t)).congr_of_eventuallyEq h2))
    obtain ⟨δV, dδ⟩ : ∃ δV : ℝ → ℂ, δV = fun t =>
      (Ps (e (γ t)) (fderiv ℝ e (γ t) (charField e (γ t)))).2 := ⟨_, rfl⟩
    have heγ : Continuous fun t => e (γ t) := he.1.continuous.comp hγc
    have hδ : HasLoopWind δV 1 := by
      refine wind_cx (s := fun t => σ (e (γ t))) (hσc.comp_continuous heγ hS) (fun t => by simp only [hγp t])
        (fun t => hσ0 _ (hS t)) ?_ (fun t => by simp only [dδ, hγp t]) ?_
      · rw [dδ]
        exact ((hPs.continuousOn.comp_continuous heγ fun t => ne0 hH (hS t)).clm_apply
          (((he.1.continuous_fderiv (by simp)).comp hγc).clm_apply
            ((contDiff_charField e he.1).continuous.comp hγc))).snd
      · convert hchar using 2 with t
        have h1 := (hPS _ (hS t) _ (htan t (charField e (γ t)))).2
        have h2 : piXi H (e (γ t)) (fderiv ℝ e (γ t) (charField e (γ t))) =
            fderiv ℝ e (γ t) (charField e (γ t)) := by
          rw [piXi, hla _ (hγ t).1]; simp
        rw [h2] at h1
        rw [h1, dδ]
    have hmain := hasLoopWind_mul (wind_rev ccw_wind) hδ
    norm_num at hmain
    have hDl : Continuous fun t => D (ccwLoop 1 t) :=
      hDc.comp_continuous ccw_wind.1 fun t => hUΩ (hccU t)
    refine wind_real hmain hDl (fun t => by simp only [ccw_wind.2.1 t]) (fun t => hD0 _ (hccU t)) fun t => ?_
    -- the two tangent vectors
    obtain ⟨z, dz⟩ : ∃ z, z = ccwLoop 1 t := ⟨_, rfl⟩
    have hz0 : z ≠ 0 := by rw [dz]; exact ccw_wind.2.2.1 t
    have hzU := hccU t
    rw [← dz] at hzU
    have hdΦ := ((hΦa z (hUΩ hzU)).differentiableAt (by simp)).hasFDerivAt
    have hdz : HasDerivAt (ccwLoop 1) (2 * π * Complex.I * z) t := by
      have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I) ((2 * π : ℂ) * Complex.I) t := by
        have := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
        simpa using this
      have h2 := h1.cexp.const_mul (((1 : ℝ) : ℂ))
      refine h2.congr_deriv ?_
      rw [dz, ccwLoop]; ring
    have h1 : HasDerivAt (fun s => e (γ s)) (fderiv ℝ Φ (z, 0) (2 * π * Complex.I * z, 0)) t := by
      have k1 : HasDerivAt (fun s => ((ccwLoop 1 s, 0) : ℂ × ℂ)) (2 * π * Complex.I * z, 0) t :=
        hdz.prodMk (hasDerivAt_const t (0 : ℂ))
      rw [dz] at hdΦ
      have k2 := hdΦ.comp_hasDerivAt t k1
      rw [← dz] at k2
      refine k2.congr_of_eventuallyEq (Eventually.of_forall fun s => (hγe s).symm)
    obtain ⟨p, -, hp⟩ := lift_deriv he.1 (he.2.2.2.2 _ (hγ t).1) hγc.continuousAt h1
    have h2 : HasDerivAt (fun b : ℝ => e (g (t, b))) (fderiv ℝ Φ (z, 0) (0, 1)) 0 := by
      have k0 : HasDerivAt (fun b : ℝ => (b : ℂ)) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have k1 : HasDerivAt (fun b : ℝ => ((z, (b : ℂ)) : ℂ × ℂ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) z).prodMk k0
      have hdΦ' : HasFDerivAt Φ (fderiv ℝ Φ (z, 0)) ((fun b : ℝ => ((z, (b : ℂ)) : ℂ × ℂ)) 0) := by
        simpa using hdΦ
      have k2 := hdΦ'.comp_hasDerivAt (0 : ℝ) k1
      refine k2.congr_of_eventuallyEq ?_
      have : ∀ᶠ b : ℝ in 𝓝 0, |b| < c := by
        have := ball_mem_nhds (0 : ℝ) hc
        filter_upwards [this] with b hb; simpa using hb
      filter_upwards [this] with b hb
      rw [← (hg t b hb).2, dz]; rfl
    have hgt : g (t, 0) = γ t := hg0 t
    obtain ⟨w, -, hw⟩ := lift_deriv he.1 (g := fun b : ℝ => g (t, b)) (s := 0)
      (by simp only [hgt]; exact he.2.2.2.2 _ (hγ t).1) (by fun_prop) h2
    simp only [hgt] at hw
    -- the computation
    obtain ⟨A, dA⟩ : ∃ A : ℂ →L[ℝ] V 1, A = fderiv ℝ e (γ t) := ⟨_, rfl⟩
    obtain ⟨x, dx⟩ : ∃ x, x = e (γ t) := ⟨_, rfl⟩
    have hx : H x = 1 := by rw [dx]; exact hS t
    have hΦx : Φ (z, 0) = x := by rw [dz, dx]; exact hγe t
    have hΛ : ∀ v : ℂ, liouville x (A v) = (charField e (γ t)).re * v.im - (charField e (γ t)).im * v.re := by
      intro v
      have hv : v = v.re • (1 : ℂ) + (v.im • Complex.I + 0) := by apply Complex.ext <;> simp
      have h0 : liouville x 0 = 0 := by simp [liouville, omega0, dot]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_add, map_smul, map_zero, lio, lio, h0, dA, dx]
      simp only [charField, ds, dt]; ring
    have hP1 : ∀ v : ℂ, (Ps x (A v)).1 = Complex.I * (liouville x (A v) : ℂ) := fun v =>
      (hPS x hx _ (by rw [dA, dx]; exact htan t v)).1
    have e1 : (2 * π * Complex.I * z) • g₁ z = Ps x (A p) := by
      rw [← hζ z hzU, hΦx, hPS1 x hx, dA, hp]
    have e2 : g₂ z = Ps x (A w) := by
      rw [dg₂]; simp only
      rw [hΦx, hPS1 x hx, dA, hw]
    have hdet : (2 * π * Complex.I * z) * D z = Complex.I * ((w.re * p.im - w.im * p.re : ℝ) : ℂ) * δV t := by
      have e3 : (2 * π * Complex.I * z) * D z = dd (Ps x (A p)) (Ps x (A w)) := by
        rw [dD]; simp only
        rw [← dd_smul, e1, e2]
      have e4 : (w.re * p.im - w.im * p.re : ℝ) • charField e (γ t) =
          liouville x (A p) • w - liouville x (A w) • p := by
        rw [hΛ, hΛ]
        apply Complex.ext <;> simp <;> ring
      have e5 : ((w.re * p.im - w.im * p.re : ℝ) : ℂ) * δV t =
          (liouville x (A p) : ℂ) * (Ps x (A w)).2 - (liouville x (A w) : ℂ) * (Ps x (A p)).2 := by
        have := congrArg (fun v => (Ps x (A v)).2) e4
        simp only [map_smul, map_sub, Prod.smul_snd, Prod.snd_sub] at this
        simp only [Complex.real_smul] at this
        rw [dδ]; simp only
        rw [← dA, ← dx]; exact this
      rw [e3, mul_assoc, e5, dd, hP1, hP1]; ring
    refine ⟨(w.re * p.im - w.im * p.re) / (2 * π), ?_⟩
    have hzi : ccwLoop 1 (-t) = z⁻¹ := by
      rw [dz, ccwLoop, ccwLoop, Complex.ofReal_one, one_mul, one_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    rw [hzi, ← dz]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hII := Complex.I_ne_zero
    have : D z = Complex.I * ((w.re * p.im - w.im * p.re : ℝ) : ℂ) * δV t / (2 * π * Complex.I * z) := by
      rw [← hdet]; field_simp
    rw [this]; push_cast; field_simp
  have := hasLoopWind_unique hsum hbd
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib] at this
  simp at this
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1)
    (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (κ : ℂ → ℤ)
    (hκ : ∀ w₀ ∈ Γ₀, ∃ (T : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1), 0 < T ∧
      ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧
      (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧
      (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
          ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      HasLoopWind (fun t => xiCoordC H (y (t, 0))
        (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)))) (κ w₀)) :
    ∑ w₀ ∈ Γ₀, κ w₀ = -(Γ₀.card : ℤ) :=
  sum_hasLoopWind_fibre_graphChart_aux H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hu₀ c Φ hΦ hlift κ hκ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- **The total winding number of the fibres of a graph chart at the punctures.** Let `Φ (z, b)` be a graph chart around the
`J̃`-holomorphic punctured disk `(Γ₀, u₀)` with boundary on the spanning disk `e` and winding once around the nicely elliptic point
`e z₀`, and suppose that the boundary fibres `Φ (e^{2πit}, b)`, `b` real, lift continuously to `e`. Suppose that at each `w₀ ∈ Γ₀`
the chart, in the cylindrical end at `w₀` and in `ℝ × S`, converges with all derivatives to `(-T s + a (t, b), y (t, b))`, where
`T > 0` and `y (t, b) ∈ S`. Let `κ w₀` be the winding number of `t ↦ π (∂₁ y (t, 0))` in the global frame of the contact
structure. Then `∑ κ w₀ = -#Γ₀`. -/
theorem sum_hasLoopWind_fibre_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1)
    (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (κ : ℂ → ℤ)
    (hκ : ∀ w₀ ∈ Γ₀, ∃ (T : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1), 0 < T ∧
      ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧
      (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧
      (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
          ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      HasLoopWind (fun t => xiCoordC H (y (t, 0))
        (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)))) (κ w₀)) :
    ∑ w₀ ∈ Γ₀, κ w₀ = -(Γ₀.card : ℤ) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hu₀ c Φ hΦ hlift κ hκ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
