import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Theorems.Thm_FiniteEnergyPlane_eventually_ne_of_divergence_mul_nonneg
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Compactness.Lindelof
import Theorems.Thm_FiniteEnergyPlane_exists_local_separatrices
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Module.Cardinality

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

private theorem nsc_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem nsc_uniq {Z : ℂ → ℂ} {L : ℝ≥0} (hZ : LipschitzWith L Z) {f g : ℝ → ℂ} {a b s : ℝ}
    (hs : s ∈ Icc a b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (Z (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (Z (g t)) t) (h : f s = g s) :
    ∀ t ∈ Icc a b, f t = g t := by
  intro t ht
  rcases le_total s t with h1 | h1
  · have hsub : ∀ x ∈ Icc s b, x ∈ Icc a b := fun x hx => ⟨hs.1.trans hx.1, hx.2⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => Z) (s := fun _ => univ) (K := L)
      (fun _ _ => hZ.lipschitzOnWith)
      (fun x hx => (hf x (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (hsub x ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun x hx => (hg x (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (hsub x ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _) h
      ⟨h1, ht.2⟩
  · have hsub : ∀ x ∈ Icc a s, x ∈ Icc a b := fun x hx => ⟨hx.1, hx.2.trans hs.2⟩
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => Z) (s := fun _ => univ) (K := L)
      (fun _ _ => hZ.lipschitzOnWith)
      (fun x hx => (hf x (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (hsub x ⟨hx.1.le, hx.2⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun x hx => (hg x (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (hsub x ⟨hx.1.le, hx.2⟩)).hasDerivWithinAt) (fun _ _ => mem_univ _) h
      ⟨ht.1, h1⟩

private theorem nsc_shift {Z : ℂ → ℂ} {f : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (Z (f t)) t) (s : ℝ) :
    ∀ t, HasDerivAt (fun t => f (s + t)) (Z (f (s + t))) t := by
  intro t
  have h3 := (hf (s + t)).scomp t ((hasDerivAt_id' t).const_add s)
  simpa [Function.comp_def] using h3

end FiniteEnergyPlane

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

open Metric Filter Topology Set
open scoped ContDiff

/-- Smooth family of solutions of `X + a Y`, `|a| < 1`, with a fixed starting point. -/
private theorem nsc_family {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hXs : HasCompactSupport X) (hYs : HasCompactSupport Y) :
    ∃ F : ℂ → ℝ × ℝ → ℂ, ∀ w, ContDiff ℝ ∞ (F w) ∧ (∀ a, F w (a, 0) = w) ∧
      ∀ a, |a| < 1 → ∀ t, HasDerivAt (fun t => F w (a, t)) (X (F w (a, t)) + a • Y (F w (a, t))) t := by
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set Ξ : ℂ × ℝ → ℂ × ℝ := fun q => (θ q.2 • (X q.1 + q.2 • Y q.1), 0) with hΞ
  have hΞs : ContDiff ℝ ∞ Ξ := by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => θ q.2 := θ.contDiff.comp contDiff_snd
    exact (h1.smul ((hX.comp contDiff_fst).add (contDiff_snd.smul (hY.comp contDiff_fst)))).prodMk
      contDiff_const
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨd, -, -⟩ := FlowCalculus.exists_smooth_flow_of_compact_support Ξ hΞs
    ⟨(tsupport X ∪ tsupport Y) ×ˢ closedBall (0 : ℝ) 2, (hXs.union hYs).prod (isCompact_closedBall _ _),
      fun q hq => by
        by_cases h2 : q.2 ∈ closedBall (0 : ℝ) 2
        · have h1 : q.1 ∉ tsupport X ∪ tsupport Y := fun h => hq ⟨h, h2⟩
          rw [mem_union, not_or] at h1
          simp [hΞ, image_eq_zero_of_notMem_tsupport h1.1, image_eq_zero_of_notMem_tsupport h1.2]
        · have : θ q.2 = 0 := θ.zero_of_le_dist (by
            rw [mem_closedBall, not_le] at h2; exact h2.le)
          simp [hΞ, this]⟩
  refine ⟨fun w q => (Ψ q.2 (w, q.1)).1, fun w => ⟨?_, fun a => by simp [hΨ0], fun a ha t => ?_⟩⟩
  · exact contDiff_fst.comp (hΨ.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)))
  have h2 : ∀ t, HasDerivAt (fun s => (Ψ s (w, a)).2) 0 t := fun t => by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := Ψ t (w, a))).comp_hasDerivAt t (hΨd t (w, a))
    exact this.congr_deriv (by simp [hΞ])
  have h3 : (Ψ t (w, a)).2 = a := by
    have := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) t 0
    simpa [hΨ0] using this
  have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := Ψ t (w, a))).comp_hasDerivAt t (hΨd t (w, a))
  refine h4.congr_deriv ?_
  have h5 : θ a = 1 := θ.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]; exact ha.le)
  simp only [hΞ, h3, h5, one_smul]
  rfl

private theorem nsc_countable {S : Set (ℝ × ℝ)} (h : ∀ q ∈ S, ∀ᶠ q' in 𝓝[≠] q, q' ∉ S) : S.Countable := by
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro q hq
    exact _root_.disjoint_iff.1 (disjoint_principal_right.2 (h q hq))
  exact countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := S))

/-- Only countably many parameters allow a solution from `w` to `w'`. -/
private theorem nsc_bad {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpos : ∀ z, 0 ≤ nscDiv X z * h z) {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) {w w' : ℂ}
    (hF0 : ∀ a, F (a, 0) = w)
    (hFd : ∀ a, |a| < 1 → ∀ t, HasDerivAt (fun t => F (a, t))
      (X (F (a, t)) + a • nscY h (F (a, t))) t)
    (hw : h w = 0) (hw' : h w' = 0) (A : Set ℝ) (hA : ∀ a ∈ A, |a| < 1)
    (hAw : ∀ a ∈ A, X w' + a • nscY h w' ≠ 0) :
    {a | a ∈ A ∧ ∃ T > 0, F (a, T) = w' ∧
      ∃ s ∈ Icc 0 T, nscDiv X (F (a, s)) * h (F (a, s)) ≠ 0}.Countable := by
  set S : Set (ℝ × ℝ) := {q | q.1 ∈ A ∧ 0 < q.2 ∧ F q = w' ∧
      ∃ s ∈ Icc 0 q.2, nscDiv X (F (q.1, s)) * h (F (q.1, s)) ≠ 0} with hS
  have hSc : S.Countable := by
    refine nsc_countable fun q hq => ?_
    obtain ⟨a, T⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have h5 : ∀ᶠ b in 𝓝 a, |b| < 1 := continuous_abs.continuousAt.eventually_lt continuousAt_const (hA a h1)
    have := eventually_ne_of_divergence_mul_nonneg X hX h hh hpos F hF a
      (h5.mono fun b hb => hFd b hb) w hF0 hw T h2 (by rw [h3]; exact hw')
      (by rw [h3]; exact hAw a h1) h4
    filter_upwards [this] with q' hq' hq'S
    exact hq' (hq'S.2.2.1.trans h3.symm)
  refine (hSc.image Prod.fst).mono ?_
  rintro a ⟨h1, T, h2, h3, h4⟩
  exact ⟨(a, T), ⟨h1, h2, h3, h4⟩, rfl⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

private theorem nscDiv_contDiff {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (nscDiv X) := by
  have h1 : ∀ w : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ X z w := fun w =>
    (hX.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (Complex.reCLM.contDiff.comp (h1 1)).add (Complex.imCLM.contDiff.comp (h1 Complex.I))

private theorem nsc_isolated {X : ℂ → ℂ} (hX : Differentiable ℝ X) {z : ℂ}
    (hd : LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) : ∀ᶠ w in 𝓝[≠] z, X w ≠ 0 := by
  refine (hX z).hasFDerivAt.eventually_ne ?_
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)
    (LinearMap.ker_eq_bot.2 ((LinearMap.equivOfDetNeZero _ hd).injective))
  exact ⟨K, hK⟩

private theorem nsc_finite {X : ℂ → ℂ} (hX : Differentiable ℝ X) {U : Set ℂ} (hUb : Bornology.IsBounded U)
    (hfr : ∀ z ∈ frontier U, X z ≠ 0)
    (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    {z | z ∈ U ∧ X z = 0}.Finite := by
  have he : {z | z ∈ U ∧ X z = 0} = closure U ∩ {z | X z = 0} := by
    ext z
    refine ⟨fun h => ⟨subset_closure h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    by_contra h'
    exact hfr z ⟨h.1, fun h'' => h' (interior_subset h'')⟩ h.2
  have hc : IsCompact {z | z ∈ U ∧ X z = 0} := by
    rw [he]
    exact hUb.isCompact_closure.inter_right (isClosed_eq hX.continuous continuous_const)
  refine hc.finite (isDiscrete_iff_discreteTopology.2 ?_)
  rw [discreteTopology_subtype_iff]
  intro q hq
  refine _root_.disjoint_iff.1 (disjoint_principal_right.2 ?_)
  filter_upwards [nsc_isolated hX (hnd q hq.1 hq.2)] with w hw h
  exact hw h.2

/-- A solution joining two saddles meets the region where `g ≠ 0`. -/
private theorem nsc_meets {σ : ℝ → ℂ} (hσc : Continuous σ) {Cp Cq Bp Bq : Set ℂ} (hCp : IsClosed Cp)
    (hCpB : Cp ⊆ Bp) (hBp : IsOpen Bp) (hsame : (Cp ∩ Cq).Nonempty → Cp = Cq ∧ Bp = Bq)
    {G : ℂ → ℝ} (hG : ∀ z ∈ Bp, G z = 0 → z ∈ Cp) (hesc : ∃ t, σ t ∉ Bp)
    {t₁ t₂ : ℝ} (h1 : ∀ t ≤ t₁, σ t ∈ Cp) (h2 : ∀ t ≥ t₂, σ t ∈ Cq) :
    t₁ < t₂ ∧ ∃ s ∈ Icc t₁ t₂, G (σ s) ≠ 0 := by
  obtain ⟨t, ht⟩ := hesc
  have h12 : t₁ < t₂ := by
    by_contra h
    push Not at h
    obtain ⟨e, -⟩ := hsame ⟨σ t₁, h1 _ le_rfl, h2 _ h⟩
    rcases le_total t t₁ with h3 | h3
    · exact ht (hCpB (h1 t h3))
    · exact ht (hCpB (e ▸ h2 t (h.trans h3)))
  refine ⟨h12, ?_⟩
  by_contra h
  push Not at h
  have hsub : Icc t₁ t₂ ⊆ σ ⁻¹' Cp := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ((hCp.preimage hσc).inter isClosed_Icc)
      (h1 t₁ le_rfl) fun x hx y hy => ?_
    have h3 : ∀ᶠ s in 𝓝[>] x, σ s ∈ Bp :=
      mem_nhdsWithin_of_mem_nhds ((hBp.preimage hσc).mem_nhds (hCpB hx.1))
    obtain ⟨s, hs1, hs2⟩ := (h3.and (Ioc_mem_nhdsGT (lt_min hy hx.2.2))).exists
    refine ⟨s, hG _ hs1 (h s ⟨hx.2.1.trans hs2.1.le, hs2.2.trans (min_le_right _ _)⟩), hs2.1,
      hs2.2.trans (min_le_left _ _)⟩
  obtain ⟨e, -⟩ := hsame ⟨σ t₂, hsub ⟨h12.le, le_rfl⟩, h2 _ le_rfl⟩
  rcases le_total t t₁ with h3 | h3
  · exact ht (hCpB (h1 t h3))
  · rcases le_total t t₂ with h4 | h4
    · exact ht (hCpB (hsub ⟨h3, h4⟩))
    · exact ht (hCpB (e ▸ h2 t h4))

/-- Pairwise disjoint small balls around the saddles. -/
private theorem nsc_radii {S O : Set ℂ} (hS : S.Finite) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ r : ℂ → ℝ, (∀ p ∈ S, 0 < r p ∧ ball p (r p) ⊆ O) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ z, dist z p < r p → dist z q < r q → p = q := by
  have h1 : ∀ p ∈ S, ∃ r > 0, ball p r ⊆ O ∩ (S \ {p})ᶜ := fun p hp =>
    Metric.isOpen_iff.1 (hO.inter (hS.subset sdiff_subset).isClosed.isOpen_compl) p
      ⟨hSO hp, fun h => h.2 rfl⟩
  choose! r hr0 hr using h1
  refine ⟨fun p => r p / 2, fun p hp => ⟨half_pos (hr0 p hp), fun z hz => (hr p hp
    (ball_subset_ball (by linarith [hr0 p hp]) hz)).1⟩, fun p hp q hq z h2 h3 => ?_⟩
  by_contra hne
  have h4 : dist p q < r p / 2 + r q / 2 :=
    (dist_triangle_left p q z).trans_lt (add_lt_add h2 h3)
  rcases le_total (r p) (r q) with h | h
  · exact (hr q hq (mem_ball.2 (by linarith) : p ∈ ball q (r q))).2 ⟨hp, hne⟩
  · exact (hr p hp (mem_ball'.2 (by linarith) : q ∈ ball p (r p))).2 ⟨hq, fun h => hne h.symm⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

/-- The compactly supported case. -/
private theorem nsc_F3 (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXs : HasCompactSupport X) (U : Set ℂ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0)
    (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hdiv : ∀ z ∈ U, X z = 0 → nscDiv X z ≠ 0) :
    ∃ (g : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ g ∧ IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ δ > 0, ∃ a : ℝ, |a| < δ ∧
        (∀ z ∈ U, X z + a • nscY g z = 0 →
          LinearMap.det (fderiv ℝ (fun z => X z + a • nscY g z) z : ℂ →ₗ[ℝ] ℂ) ≠ 0) ∧
        ∀ σ : ℝ → ℂ, (∀ τ, HasDerivAt σ (X (σ τ) + a • nscY g (σ τ)) τ) →
          X (σ 0) + a • nscY g (σ 0) ≠ 0 →
          ∀ z₁ ∈ U, ∀ z₂ ∈ U, X z₁ + a • nscY g z₁ = 0 →
            LinearMap.det (fderiv ℝ (fun z => X z + a • nscY g z) z₁ : ℂ →ₗ[ℝ] ℂ) < 0 →
            X z₂ + a • nscY g z₂ = 0 →
            LinearMap.det (fderiv ℝ (fun z => X z + a • nscY g z) z₂ : ℂ →ₗ[ℝ] ℂ) < 0 →
            ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  have hXD : Differentiable ℝ X := hX.differentiable (by simp)
  have hDc := (nscDiv_contDiff hX).continuous
  set S : Set ℂ := {p | (p ∈ U ∧ X p = 0) ∧ LinearMap.det (fderiv ℝ X p : ℂ →ₗ[ℝ] ℂ) < 0} with hSd
  have hS : S.Finite := (nsc_finite hXD hUb hfr hnd).subset fun p hp => hp.1
  have hOo : IsOpen (U ∩ {z | nscDiv X z ≠ 0}) := hU.inter (isOpen_ne_fun hDc continuous_const)
  obtain ⟨r, hr, hrd⟩ := nsc_radii hS hOo fun p hp => ⟨hp.1.1, hdiv p hp.1.1 hp.1.2⟩
  have hloc : ∀ p ∈ S, ∃ (R κ : ℝ) (C W : Set ℂ), 0 < R ∧ R < r p ∧ 0 < κ ∧ IsCompact C ∧
      C ⊆ ball p R ∧ p ∈ C ∧ W ⊆ C ∧ W.Finite ∧ p ∉ W ∧
      ∀ Z : ℂ → ℂ, Differentiable ℝ Z → (∃ L : ℝ≥0, LipschitzWith L Z) → Z p = 0 →
        (∀ z ∈ C, Z z = X z) →
        (∀ z ∈ closedBall p R, ‖fderiv ℝ Z z - fderiv ℝ X z‖ ≤ κ) →
        (∀ z ∈ closedBall p R, Z z = 0 → z = p) ∧
        ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (Z (σ t)) t) → σ 0 ≠ p →
          (Tendsto σ atBot (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≤ t₁, σ t ∈ C) ∧
          (Tendsto σ atTop (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≥ t₁, σ t ∈ C) ∧
          ∃ t, σ t ∉ closedBall p R := by
    intro p hp
    obtain ⟨R, h1, h2, κ, h3, C, W, h4, h5, h6, h7, h8, h9, h10⟩ :=
      exists_local_separatrices X hX hXs p hp.1.2 hp.2 (r p) (hr p hp).1
    exact ⟨R, κ, C, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  choose! R κ C W hR hRr hκ hC hCR hpC hWC hW hpW hsep using hloc
  have hdisj : ∀ p ∈ S, ∀ q ∈ S, ∀ z ∈ closedBall p (R p), z ∈ closedBall q (R q) → p = q :=
    fun p hp q hq z h1 h2 => hrd p hp q hq z (lt_of_le_of_lt h1 (hRr p hp))
      (lt_of_le_of_lt h2 (hRr q hq))
  have hballO : ∀ p ∈ S, closedBall p (R p) ⊆ U ∩ {z | nscDiv X z ≠ 0} := fun p hp =>
    (closedBall_subset_ball (hRr p hp)).trans (hr p hp).2
  set O : Set ℂ := ⋃ p ∈ S, ball p (R p) \ C p with hOd
  have hO : IsOpen O := isOpen_biUnion fun p hp => isOpen_ball.sdiff (hC p hp).isClosed
  obtain ⟨g₀, hg₀s, hg₀, hg₀r⟩ := hO.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hg₀0 : ∀ z, 0 ≤ g₀ z := fun z => (hg₀r ⟨z, rfl⟩).1
  have hg₀O : ∀ z, g₀ z = 0 ↔ z ∉ O := fun z => by
    rw [← hg₀s, Function.mem_support, not_not]
  set g : ℂ → ℝ := fun z => g₀ z * nscDiv X z with hgd
  have hg : ContDiff ℝ ∞ g := hg₀.mul (nscDiv_contDiff hX)
  set K : Set ℂ := ⋃ p ∈ S, closedBall p (R p) with hKd
  have hK : IsCompact K := hS.isCompact_biUnion fun p _ => isCompact_closedBall _ _
  have hKU : K ⊆ U := iUnion₂_subset fun p hp => (hballO p hp).trans inter_subset_left
  have hgK : tsupport g ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    have h1 : z ∈ O := by
      by_contra h
      exact hz (by simp only [hgd, (hg₀O z).2 h, zero_mul])
    exact iUnion₂_mono (fun p _ => sdiff_subset.trans ball_subset_closedBall) h1
  have hgs : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  have hY := nscY_contDiff hg
  have hYD : Differentiable ℝ (nscY g) := hY.differentiable (by simp)
  have hYoff : ∀ z ∉ K, nscY g =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
    have h1 : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h => hy (hgK h)] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    apply Complex.ext <;> simp [nscY, dt, ds, h2]
  have hYs : HasCompactSupport (nscY g) := HasCompactSupport.intro hK fun z hz => (hYoff z hz).eq_of_nhds
  have hcs : ∀ a : ℝ, HasCompactSupport fun z => X z + a • nscY g z := fun a =>
    hXs.add (HasCompactSupport.intro hK fun z hz => by
      show a • nscY g z = 0
      rw [(hYoff z hz).eq_of_nhds, smul_zero])
  -- on the arcs
  have hCO : ∀ p ∈ S, ∀ z ∈ C p, g₀ z = 0 := by
    intro p hp z hz
    rw [hg₀O]
    intro h
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 h
    have : p = q := hdisj p hp q hq z (ball_subset_closedBall (hCR p hp hz)) (ball_subset_closedBall hzq.1)
    subst this
    exact hzq.2 hz
  have hYC : ∀ p ∈ S, ∀ z ∈ C p, nscY g z = 0 := by
    intro p hp z hz
    have h0 := hCO p hp z hz
    have h1 : fderiv ℝ g₀ z = 0 := by
      refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [h0]; exact hg₀0 y
    have h2 : fderiv ℝ g z = 0 := by
      have := fderiv_mul (𝕜 := ℝ) ((hg₀.differentiable (by simp)) z)
        (((nscDiv_contDiff hX).differentiable (by simp)) z)
      rw [show g = g₀ * nscDiv X from rfl, this, h0, h1]
      simp
    apply Complex.ext <;> simp [nscY, dt, ds, h2]
  have hpos : ∀ z, 0 ≤ nscDiv X z * g z := fun z => by
    have : nscDiv X z * g z = g₀ z * nscDiv X z ^ 2 := by simp only [hgd]; ring
    rw [this]; exact mul_nonneg (hg₀0 z) (sq_nonneg _)
  have hG : ∀ p ∈ S, ∀ z ∈ ball p (R p), nscDiv X z * g z = 0 → z ∈ C p := by
    intro p hp z hz h
    by_contra hzC
    have h1 : nscDiv X z ≠ 0 := (hballO p hp (ball_subset_closedBall hz)).2
    have h2 : g₀ z = 0 := by
      have : g₀ z * nscDiv X z ^ 2 = 0 := by rw [← h]; simp only [hgd]; ring
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ h1)
    exact (hg₀O z).1 h2 (mem_iUnion₂.2 ⟨p, hp, hz, hzC⟩)
  have hZd : ∀ (a : ℝ) (z : ℂ), HasFDerivAt (fun z => X z + a • nscY g z)
      (fderiv ℝ X z + a • fderiv ℝ (nscY g) z) z := fun a z =>
    (hXD z).hasFDerivAt.add ((hYD z).hasFDerivAt.const_smul a)
  -- smallness of the parameter
  obtain ⟨B, hB⟩ := (hYs.fderiv ℝ).exists_bound_of_continuous (hY.continuous_fderiv (by simp))
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), |a| < 1 ∧ ∀ p ∈ S, |a| * B < κ p ∧
      LinearMap.det (fderiv ℝ X p + a • fderiv ℝ (nscY g) p : ℂ →L[ℝ] ℂ).toLinearMap ≠ 0 := by
    refine (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp)).and
      ((hS.eventually_all).2 fun p hp => ?_)
    refine (((continuous_abs.mul continuous_const).continuousAt).eventually_lt continuousAt_const
      (by simpa using hκ p hp)).and ?_
    have h1 : Continuous fun a : ℝ =>
        LinearMap.det (fderiv ℝ X p + a • fderiv ℝ (nscY g) p : ℂ →L[ℝ] ℂ).toLinearMap := by
      simp only [nsc_det]
      simp only [_root_.add_apply, _root_.smul_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im]
      fun_prop
    exact h1.continuousAt.eventually_ne (by simpa using hp.2.ne)
  obtain ⟨δ₁, hδ₁, hsm⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨F, hF⟩ := nsc_family hX hY hXs hYs
  have hsepZ : ∀ a : ℝ, |a| < δ₁ → ∀ p ∈ S,
      (∀ z ∈ closedBall p (R p), X z + a • nscY g z = 0 → z = p) ∧
        ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t) + a • nscY g (σ t)) t) → σ 0 ≠ p →
          (Tendsto σ atBot (𝓝 p) → ∃ t₁, σ t₁ ∈ W p ∧ ∀ t ≤ t₁, σ t ∈ C p) ∧
          (Tendsto σ atTop (𝓝 p) → ∃ t₁, σ t₁ ∈ W p ∧ ∀ t ≥ t₁, σ t ∈ C p) ∧
          ∃ t, σ t ∉ closedBall p (R p) := by
    intro a ha p hp
    have hs := (hsm (y := a) (by simpa using ha)).2 p hp
    refine hsep p hp (fun z => X z + a • nscY g z) (fun z => (hZd a z).differentiableAt) ?_ ?_ ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun z => X z + a • nscY g z := hX.add (hY.const_smul a)
      exact h1.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hcs a) (by simp)
    · simp only [hp.1.2, hYC p hp p (hpC p hp), smul_zero, add_zero]
    · intro z hz
      simp only [hYC p hp z hz, smul_zero, add_zero]
    · intro z _
      rw [(hZd a z).fderiv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB z) (abs_nonneg a)).trans hs.1.le
  -- the bad parameters
  set A : Set ℝ := {a | |a| < min δ₁ 1} with hA
  set bad : Set ℝ := ⋃ p ∈ S, ⋃ w ∈ W p, ⋃ q ∈ S, ⋃ w' ∈ W q, {a | a ∈ A ∧ ∃ T > 0, F w (a, T) = w' ∧
      ∃ s ∈ Icc 0 T, nscDiv X (F w (a, s)) * g (F w (a, s)) ≠ 0} with hbad
  have hbadc : bad.Countable := by
    refine hS.countable.biUnion fun p hp => (hW p hp).countable.biUnion fun w hw =>
      hS.countable.biUnion fun q hq => (hW q hq).countable.biUnion fun w' hw' => ?_
    refine nsc_bad hX hg hpos (hF w).1 (hF w).2.1 (hF w).2.2 ?_ ?_ A
      (fun a ha => lt_of_lt_of_le ha (min_le_right _ _)) fun a ha h => ?_
    · simp only [hgd, hCO p hp w (hWC p hp hw), zero_mul]
    · simp only [hgd, hCO q hq w' (hWC q hq hw'), zero_mul]
    · have := (hsepZ a (lt_of_lt_of_le ha (min_le_left _ _)) q hq).1 w'
        (ball_subset_closedBall (hCR q hq (hWC q hq hw'))) h
      exact hpW q hq (this ▸ hw')
  refine ⟨g, K, hg, hK, hKU, hgK, fun δ hδ => ?_⟩
  obtain ⟨a, hab, hac⟩ := (hbadc.dense_compl ℝ).exists_mem_open isOpen_ball
    (nonempty_ball.2 (lt_min hδ (lt_min hδ₁ one_pos)) : (ball (0 : ℝ) (min δ (min δ₁ 1))).Nonempty)
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hac
  have haA : a ∈ A := hac.2
  have ha1 : |a| < δ₁ := lt_of_lt_of_le haA (min_le_left _ _)
  have ha2 : |a| < 1 := lt_of_lt_of_le haA (min_le_right _ _)
  have hs := (hsm (y := a) (by simpa using ha1)).2
  have hoffK : ∀ z ∉ K, X z + a • nscY g z = X z ∧
      fderiv ℝ (fun z => X z + a • nscY g z) z = fderiv ℝ X z := by
    intro z hz
    have h1 : (fun z => X z + a • nscY g z) =ᶠ[𝓝 z] X := by
      filter_upwards [hYoff z hz] with y hy
      rw [hy, smul_zero, add_zero]
    exact ⟨h1.eq_of_nhds, h1.fderiv_eq⟩
  have hsad : ∀ z ∈ U, X z + a • nscY g z = 0 →
      LinearMap.det (fderiv ℝ (fun z => X z + a • nscY g z) z : ℂ →ₗ[ℝ] ℂ) < 0 → z ∈ S := by
    intro z hzU h0 hd
    by_cases hz : z ∈ K
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      rw [(hsepZ a ha1 p hp).1 z hzp h0]; exact hp
    · obtain ⟨e1, e2⟩ := hoffK z hz
      rw [e1] at h0
      rw [e2] at hd
      exact ⟨⟨hzU, h0⟩, hd⟩
  refine ⟨a, hac.1, fun z hzU h0 => ?_, ?_⟩
  · by_cases hz : z ∈ K
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      rw [(hsepZ a ha1 p hp).1 z hzp h0, (hZd a p).fderiv]
      exact (hs p hp).2
    · obtain ⟨e1, e2⟩ := hoffK z hz
      rw [e1] at h0
      rw [e2]
      exact hnd z hzU h0
  rintro σ hσ hσ0 p hpU q hqU hp0 hpd hq0 hqd ⟨hl1, hl2⟩
  have hp := hsad p hpU hp0 hpd
  have hq := hsad q hqU hq0 hqd
  obtain ⟨H1, -, H3⟩ := (hsepZ a ha1 p hp).2 σ hσ fun h => hσ0 (by rw [h]; exact hp0)
  obtain ⟨-, H2, -⟩ := (hsepZ a ha1 q hq).2 σ hσ fun h => hσ0 (by rw [h]; exact hq0)
  obtain ⟨t₁, hw, ht₁⟩ := H1 hl1
  obtain ⟨t₂, hw', ht₂⟩ := H2 hl2
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  obtain ⟨t, ht⟩ := H3
  obtain ⟨h12, s, hs1, hs2⟩ := nsc_meets hσc (hC p hp).isClosed (hCR p hp) isOpen_ball
    (Bq := ball q (R q)) (fun ⟨z, hz1, hz2⟩ => by
      have : p = q := hdisj p hp q hq z (ball_subset_closedBall (hCR p hp hz1))
        (ball_subset_closedBall (hCR q hq hz2))
      subst this; exact ⟨rfl, rfl⟩) (G := fun z => nscDiv X z * g z) (hG p hp)
    ⟨t, fun h => ht (ball_subset_closedBall h)⟩ ht₁ ht₂
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L fun z => X z + a • nscY g z := by
    have h1 : ContDiff ℝ ∞ fun z => X z + a • nscY g z := hX.add (hY.const_smul a)
    exact h1.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hcs a) (by simp)
  have hFσ : ∀ τ ∈ Icc 0 (t₂ - t₁), F (σ t₁) (a, τ) = σ (t₁ + τ) :=
    nsc_uniq hL (s := 0) ⟨le_rfl, by linarith⟩ (fun τ _ => (hF (σ t₁)).2.2 a ha2 τ)
      (fun τ _ => nsc_shift (Z := fun z => X z + a • nscY g z) hσ t₁ τ)
      (by rw [(hF (σ t₁)).2.1, add_zero])
  refine hab ?_
  refine mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨σ t₁, hw, mem_iUnion₂.2 ⟨q, hq, mem_iUnion₂.2 ⟨σ t₂, hw',
    haA, t₂ - t₁, by linarith, ?_, s - t₁, ⟨by linarith [hs1.1], by linarith [hs1.2]⟩, ?_⟩⟩⟩⟩
  · rw [hFσ _ ⟨by linarith, le_rfl⟩, add_sub_cancel]
  · rw [hFσ _ ⟨by linarith [hs1.1], by linarith [hs1.2]⟩, add_sub_cancel]
    exact hs2

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

private theorem exists_exact_change_no_saddle_connection_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0)
    (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hdiv : ∀ z ∈ U, X z = 0 → (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0) :
    ∃ (g : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ g ∧ IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ δ > 0, ∃ a : ℝ, |a| < δ ∧ ∀ Y : ℂ → ℂ, (∀ z, Y z = X z + a • (⟨dt g z, -ds g z⟩ : ℂ)) →
        (∀ z ∈ U, Y z = 0 → LinearMap.det (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) ≠ 0) ∧
        ∀ σ : ℝ → ℂ, (∀ τ, HasDerivAt σ (Y (σ τ)) τ) → range σ ⊆ U → Y (σ 0) ≠ 0 →
          ∀ z₁ ∈ U, ∀ z₂ ∈ U, Y z₁ = 0 → LinearMap.det (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) < 0 →
            Y z₂ = 0 → LinearMap.det (fderiv ℝ Y z₂ : ℂ →ₗ[ℝ] ℂ) < 0 →
            ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  obtain ⟨R, hR⟩ := hUb.isCompact_closure.isBounded.subset_ball (0 : ℂ)
  have hRp : 0 < |R| + 1 := by positivity
  let χ : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, hRp, by linarith⟩
  set X' : ℂ → ℂ := fun z => χ z • X z with hX'
  have hXs : HasCompactSupport X' := χ.hasCompactSupport.smul_right
  have hXc : ContDiff ℝ ∞ X' := χ.contDiff.smul hX
  have hev : ∀ z ∈ closure U, X' =ᶠ[𝓝 z] X := by
    intro z hz
    have h1 : z ∈ ball (0 : ℂ) (|R| + 1) :=
      ball_subset_ball (by linarith [le_abs_self R]) (hR hz)
    filter_upwards [isOpen_ball.mem_nhds h1] with y hy
    simp only [hX', χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  have hevU : ∀ z ∈ U, X' =ᶠ[𝓝 z] X := fun z hz => hev z (subset_closure hz)
  obtain ⟨g, K, hg, hK, hKU, hgK, H⟩ := nsc_F3 X' hXc hXs U hU hUb
    (fun z hz => by rw [(hev z (frontier_subset_closure hz)).eq_of_nhds]; exact hfr z hz)
    (fun z hz h => by
      rw [(hevU z hz).eq_of_nhds] at h
      rw [(hevU z hz).fderiv_eq]; exact hnd z hz h)
    (fun z hz h => by
      rw [(hevU z hz).eq_of_nhds] at h
      rw [nscDiv, (hevU z hz).fderiv_eq]; exact hdiv z hz h)
  refine ⟨g, K, hg, hK, hKU, hgK, fun δ hδ => ?_⟩
  obtain ⟨a, ha, H1, H2⟩ := H δ hδ
  refine ⟨a, ha, fun Y hY => ?_⟩
  have hY' : ∀ z ∈ U, (fun z => X' z + a • nscY g z) =ᶠ[𝓝 z] Y := by
    intro z hz
    filter_upwards [hevU z hz] with y hy
    rw [hy, hY]; rfl
  refine ⟨fun z hz h => ?_, fun σ hσ hσU hσ0 z₁ hz₁ z₂ hz₂ a1 a2 a3 a4 => ?_⟩
  · rw [← (hY' z hz).fderiv_eq]
    exact H1 z hz ((hY' z hz).eq_of_nhds.trans h)
  · refine H2 σ (fun τ => ?_) ?_ z₁ hz₁ z₂ hz₂ ((hY' z₁ hz₁).eq_of_nhds.trans a1) ?_
      ((hY' z₂ hz₂).eq_of_nhds.trans a3) ?_
    · have := (hY' (σ τ) (hσU ⟨τ, rfl⟩)).eq_of_nhds
      rw [this]; exact hσ τ
    · have := (hY' (σ 0) (hσU ⟨0, rfl⟩)).eq_of_nhds
      rw [this]; exact hσ0
    · rw [(hY' z₁ hz₁).fderiv_eq]; exact a2
    · rw [(hY' z₂ hz₂).fderiv_eq]; exact a4

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0)
    (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hdiv : ∀ z ∈ U, X z = 0 → (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0) :
    ∃ (g : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ g ∧ IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ δ > 0, ∃ a : ℝ, |a| < δ ∧ ∀ Y : ℂ → ℂ, (∀ z, Y z = X z + a • (⟨dt g z, -ds g z⟩ : ℂ)) →
        (∀ z ∈ U, Y z = 0 → LinearMap.det (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) ≠ 0) ∧
        ∀ σ : ℝ → ℂ, (∀ τ, HasDerivAt σ (Y (σ τ)) τ) → range σ ⊆ U → Y (σ 0) ≠ 0 →
          ∀ z₁ ∈ U, ∀ z₂ ∈ U, Y z₁ = 0 → LinearMap.det (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) < 0 →
            Y z₂ = 0 → LinearMap.det (fderiv ℝ Y z₂ : ℂ →ₗ[ℝ] ℂ) < 0 →
            ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) :=
  exists_exact_change_no_saddle_connection_aux X hX U hU hUb hfr hnd hdiv

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Planar fields without saddle connections. Let `X` be a smooth vector field on `ℂ` and `U` a bounded open set without zeros of `X` on
its frontier, such that at every zero of `X` in `U` the linearization is invertible and the divergence is nonzero. There is a smooth
function `g` with compact support in `U` such that for arbitrarily small real `a` the field `Y = X + a (∂ₜg, -∂ₛg)` has only nondegenerate
zeros in `U`, and no nonconstant integral curve of `Y` in `U`, defined for all times, tends to zeros of `Y` in `U` with negative determinant
at both ends (the two zeros may be equal). -/
theorem exists_exact_change_no_saddle_connection (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hfr : ∀ z ∈ frontier U, X z ≠ 0)
    (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hdiv : ∀ z ∈ U, X z = 0 → (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0) :
    ∃ (g : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ g ∧ IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ δ > 0, ∃ a : ℝ, |a| < δ ∧ ∀ Y : ℂ → ℂ, (∀ z, Y z = X z + a • (⟨dt g z, -ds g z⟩ : ℂ)) →
        (∀ z ∈ U, Y z = 0 → LinearMap.det (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) ≠ 0) ∧
        ∀ σ : ℝ → ℂ, (∀ τ, HasDerivAt σ (Y (σ τ)) τ) → range σ ⊆ U → Y (σ 0) ≠ 0 →
          ∀ z₁ ∈ U, ∀ z₂ ∈ U, Y z₁ = 0 → LinearMap.det (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) < 0 →
            Y z₂ = 0 → LinearMap.det (fderiv ℝ Y z₂ : ℂ →ₗ[ℝ] ℂ) < 0 →
            ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  first
  | exact _root_.solution X hX U hU hUb hfr hnd hdiv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
