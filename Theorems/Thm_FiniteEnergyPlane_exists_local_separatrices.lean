import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support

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

private def NscSad (Z : ℂ → ℂ) (N : Set ℂ) (u v : ℂ →L[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ z ∈ N, ∀ w ∈ N, v (z - w) * v (Z z - Z w) - u (z - w) * u (Z z - Z w) ≤ -c * ‖z - w‖ ^ 2

private theorem NscSad.neg {Z : ℂ → ℂ} {N : Set ℂ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ} (h : NscSad Z N u v c) :
    NscSad (fun z => -Z z) N v u c := by
  intro z hz w hw
  have := h z hz w hw
  have e : -Z z - -Z w = -(Z z - Z w) := by ring
  rw [e, map_neg, map_neg]
  linarith

private theorem NscSad.neg_left {Z : ℂ → ℂ} {N : Set ℂ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ} (h : NscSad Z N u v c) :
    NscSad Z N (-u) v c := by
  intro z hz w hw
  have := h z hz w hw
  simp only [ContinuousLinearMap.neg_apply]
  linarith

private theorem NscSad.mono {Z : ℂ → ℂ} {N N' : Set ℂ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ} (h : NscSad Z N u v c)
    (hN : N' ⊆ N) : NscSad Z N' u v c := fun z hz w hw => h z (hN hz) w (hN hw)

private theorem nsc_q_deriv {Z : ℂ → ℂ} (u v : ℂ →L[ℝ] ℝ) {z₁ z₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt z₁ (Z (z₁ t)) t) (h2 : HasDerivAt z₂ (Z (z₂ t)) t) :
    HasDerivAt (fun t => v (z₁ t - z₂ t) ^ 2 - u (z₁ t - z₂ t) ^ 2)
      (2 * (v (z₁ t - z₂ t) * v (Z (z₁ t) - Z (z₂ t)) -
        u (z₁ t - z₂ t) * u (Z (z₁ t) - Z (z₂ t)))) t := by
  have hd := h1.sub h2
  have hu := u.hasFDerivAt.comp_hasDerivAt t hd
  have hv := v.hasFDerivAt.comp_hasDerivAt t hd
  refine ((hv.pow 2).sub (hu.pow 2)).congr_deriv ?_
  simp
  ring

/-- Two solutions in `N` for all negative times are separated by `u`. -/
private theorem nsc_D0 {Z : ℂ → ℂ} {N : Set ℂ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ} (hS : NscSad Z N u v c)
    (hc : 0 < c) {B : ℝ} (hB : ∀ z ∈ N, ∀ w ∈ N, ‖z - w‖ ≤ B) {z₁ z₂ : ℝ → ℂ}
    (h1 : ∀ t ≤ 0, z₁ t ∈ N ∧ HasDerivAt z₁ (Z (z₁ t)) t)
    (h2 : ∀ t ≤ 0, z₂ t ∈ N ∧ HasDerivAt z₂ (Z (z₂ t)) t)
    (hq : u (z₁ 0 - z₂ 0) ^ 2 ≤ v (z₁ 0 - z₂ 0) ^ 2) : z₁ 0 = z₂ 0 := by
  by_contra hne
  set q : ℝ → ℝ := fun t => v (z₁ t - z₂ t) ^ 2 - u (z₁ t - z₂ t) ^ 2 with hqd
  have hder : ∀ t ≤ 0, HasDerivAt q (2 * (v (z₁ t - z₂ t) * v (Z (z₁ t) - Z (z₂ t)) -
      u (z₁ t - z₂ t) * u (Z (z₁ t) - Z (z₂ t)))) t := fun t ht =>
    nsc_q_deriv u v (h1 t ht).2 (h2 t ht).2
  have hbd : ∀ t ≤ 0, deriv q t ≤ -(2 * c) * ‖z₁ t - z₂ t‖ ^ 2 := by
    intro t ht
    rw [(hder t ht).deriv]
    have := hS _ (h1 t ht).1 _ (h2 t ht).1
    linarith
  have hqc : ContinuousOn q (Iic 0) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn q (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hqc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Iic] at ht
      exact (hder t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Iic] at ht
      have := hbd t (le_of_lt ht)
      nlinarith [mul_nonneg hc.le (sq_nonneg ‖z₁ t - z₂ t‖)]
  have hcd : ContinuousAt (fun t => z₁ t - z₂ t) 0 :=
    ((h1 0 le_rfl).2.continuousAt).sub ((h2 0 le_rfl).2.continuousAt)
  obtain ⟨ε, hε, hεd⟩ := Metric.eventually_nhds_iff.1 (hcd.eventually_ne (sub_ne_zero.2 hne))
  have hstrict : StrictAntiOn q (Icc (-(ε / 2)) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hqc.mono fun t ht => ht.2) fun t ht => ?_
    rw [interior_Icc] at ht
    have h3 := hbd t ht.2.le
    have h4 : z₁ t - z₂ t ≠ 0 := hεd (by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have h5 := norm_pos_iff.2 h4
    have : 0 < 2 * c * ‖z₁ t - z₂ t‖ ^ 2 := by positivity
    linarith
  set t₁ := -(ε / 2) with ht1
  have ht10 : t₁ < 0 := by rw [ht1]; linarith
  have hq0 : 0 ≤ q 0 := by simp only [hqd]; linarith
  have hq1 : 0 < q t₁ := lt_of_le_of_lt hq0 (hstrict ⟨le_rfl, ht10.le⟩ ⟨ht10.le, le_rfl⟩ ht10)
  set k := 2 * c * (q t₁ / (‖v‖ ^ 2 + 1)) with hk
  have hk0 : 0 < k := by positivity
  have hdl : ∀ t ≤ t₁, deriv q t ≤ -k := by
    intro t ht
    have ht0 : t ≤ 0 := ht.trans ht10.le
    have h3 : q t₁ ≤ q t := hanti ht0 ht10.le ht
    have h4 : q t ≤ ‖v‖ ^ 2 * ‖z₁ t - z₂ t‖ ^ 2 := by
      have h5 : |v (z₁ t - z₂ t)| ≤ ‖v‖ * ‖z₁ t - z₂ t‖ := v.le_opNorm _
      have h6 : v (z₁ t - z₂ t) ^ 2 ≤ (‖v‖ * ‖z₁ t - z₂ t‖) ^ 2 := sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2
      simp only [hqd]
      nlinarith [sq_nonneg (u (z₁ t - z₂ t))]
    have h7 : q t₁ / (‖v‖ ^ 2 + 1) ≤ ‖z₁ t - z₂ t‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖z₁ t - z₂ t‖]
    have h8 := hbd t ht0
    have h9 : 2 * c * (q t₁ / (‖v‖ ^ 2 + 1)) ≤ 2 * c * ‖z₁ t - z₂ t‖ ^ 2 := by gcongr
    linarith
  have hanti2 : AntitoneOn (fun t => q t + k * t) (Iic t₁) := by
    have hd2 : ∀ t ≤ t₁, HasDerivAt (fun t => q t + k * t) (deriv q t + k) t := fun t ht => by
      have := (hder t (ht.trans ht10.le)).differentiableAt.hasDerivAt.add
        ((hasDerivAt_id' t).const_mul k)
      exact this.congr_deriv (by rw [mul_one])
    refine antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Iic] at ht
      exact (hd2 t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Iic] at ht
      rw [(hd2 t (le_of_lt ht)).deriv]
      linarith [hdl t (le_of_lt ht)]
  set t := t₁ - (‖v‖ ^ 2 * B ^ 2 + 1) / k with htd
  have htt : t ≤ t₁ := by
    have : 0 ≤ (‖v‖ ^ 2 * B ^ 2 + 1) / k := by positivity
    linarith
  have h3 := hanti2 (Set.mem_Iic.2 htt) (Set.mem_Iic.2 (le_refl t₁)) htt
  simp only at h3
  have h4 : k * t = k * t₁ - (‖v‖ ^ 2 * B ^ 2 + 1) := by rw [htd]; field_simp
  have h5 : q t ≤ ‖v‖ ^ 2 * B ^ 2 := by
    have ht0 : t ≤ 0 := htt.trans ht10.le
    have h6 : |v (z₁ t - z₂ t)| ≤ ‖v‖ * B :=
      (v.le_opNorm _).trans (by gcongr; exact hB _ (h1 t ht0).1 _ (h2 t ht0).1)
    have h7 : v (z₁ t - z₂ t) ^ 2 ≤ (‖v‖ * B) ^ 2 := sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2
    simp only [hqd]
    nlinarith [sq_nonneg (u (z₁ t - z₂ t))]
  linarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem nsc_eigen (A : ℂ →L[ℝ] ℂ) (x : ℝ)
    (hx : x ^ 2 - ((A 1).re + (A Complex.I).im) * x +
      ((A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im) = 0) :
    ∃ φ : ℂ →L[ℝ] ℝ, φ ≠ 0 ∧ ∀ d, φ (A d) = x * φ d := by
  have hdet : LinearMap.det ((A - x • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 0 := by
    rw [nsc_det]
    simp
    linarith
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _
    (LinearMap.range_lt_top_of_det_eq_zero hdet)
  refine ⟨LinearMap.toContinuousLinearMap f, fun h => hf ?_, fun d => ?_⟩
  · ext1 d
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L d) h
  · have h1 : f (A d - x • d) = 0 := hle (LinearMap.mem_range.2 ⟨d, by simp⟩)
    rw [map_sub, map_smul, smul_eq_mul] at h1
    show f (A d) = x * f d
    linarith

private theorem nsc_ind (A : ℂ →L[ℝ] ℂ) (u v : ℂ →L[ℝ] ℝ) (l m : ℝ) (hlm : 0 < l + m) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ d, u (A d) = l * u d) (hv' : ∀ d, v (A d) = -m * v d) :
    ∀ d, u d = 0 → v d = 0 → d = 0 := by
  intro d h1 h2
  by_contra hd
  obtain ⟨w, hw⟩ : ∃ w, u w ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (ContinuousLinearMap.ext h)
  have hli : LinearIndependent ℝ ![d, w] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h3 := congrArg u hab
    simp only [map_add, map_smul, smul_eq_mul, h1, mul_zero, zero_add, map_zero] at h3
    have hb : b = 0 := (mul_eq_zero.1 h3).resolve_right hw
    subst hb
    rw [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right hd, rfl⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [Complex.finrank_real_complex])
  have hsp : ∀ x : ℂ, ∃ a b : ℝ, a • d + b • w = x := by
    intro x
    have h4 : x ∈ Submodule.span ℝ (Set.range ![d, w]) := hspan ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty] at h4
    exact Submodule.mem_span_pair.1 h4
  have hvw : v w = 0 := by
    obtain ⟨a, b, hab⟩ := hsp (A w)
    have e1 := congrArg u hab
    have e2 := congrArg v hab
    rw [hu] at e1
    rw [hv'] at e2
    simp only [map_add, map_smul, smul_eq_mul, h1, h2, mul_zero, zero_add] at e1 e2
    have hb : b = l := mul_right_cancel₀ hw e1
    rw [hb] at e2
    have h5 : (l + m) * v w = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hlm.ne'
  refine hv0 (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨a, b, hab⟩ := hsp x
  rw [← hab]
  simp only [map_add, map_smul, smul_eq_mul, h2, hvw, mul_zero, add_zero, _root_.zero_apply]

private theorem nsc_alg (l m K M n α β U V D a b a' b' : ℝ) (hl0 : 0 < l) (hm0 : 0 < m) (hK0 : 0 < K)
    (hM : M = U ^ 2 + V ^ 2 + 1) (a1 : 1 ≤ α) (a4 : α ≤ 4) (b1 : 1 ≤ β) (b4 : β ≤ 4)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D) (hn : n = min l m)
    (hue : |a'| ≤ U * (n / (8 * K ^ 2 * M) * D)) (hve : |b'| ≤ V * (n / (8 * K ^ 2 * M) * D))
    (hud : |a| ≤ U * D) (hvd : |b| ≤ V * D) (hKd : D ^ 2 ≤ K ^ 2 * (a ^ 2 + b ^ 2)) :
    β * (b * (-m * b + b')) - α * (a * (l * a + a')) ≤ -(n / (2 * K ^ 2)) * D ^ 2 := by
  have hn0 : 0 < n := hn ▸ lt_min hl0 hm0
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = n / (8 * K ^ 2 * M) := ⟨_, rfl⟩
  rw [← hκ] at hue hve
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have p1 : -(a * a') ≤ U ^ 2 * κ * D ^ 2 := by
    calc -(a * a') ≤ |a * a'| := neg_le_abs _
      _ = |a| * |a'| := abs_mul _ _
      _ ≤ (U * D) * (U * (κ * D)) := by gcongr
      _ = _ := by ring
  have p2 : b * b' ≤ V ^ 2 * κ * D ^ 2 := by
    calc b * b' ≤ |b * b'| := le_abs_self _
      _ = |b| * |b'| := abs_mul _ _
      _ ≤ (V * D) * (V * (κ * D)) := by gcongr
      _ = _ := by ring
  have q1 : α * -(a * a') ≤ 4 * (U ^ 2 * κ * D ^ 2) :=
    (mul_le_mul_of_nonneg_left p1 (by linarith)).trans
      (mul_le_mul_of_nonneg_right a4 (by positivity))
  have q2 : β * (b * b') ≤ 4 * (V ^ 2 * κ * D ^ 2) :=
    (mul_le_mul_of_nonneg_left p2 (by linarith)).trans
      (mul_le_mul_of_nonneg_right b4 (by positivity))
  have q3 : n * a ^ 2 ≤ α * (l * a ^ 2) := by
    have h1 : n * a ^ 2 ≤ l * a ^ 2 := by gcongr; exact hn ▸ min_le_left _ _
    have h2 : 1 * (l * a ^ 2) ≤ α * (l * a ^ 2) := by gcongr
    linarith
  have q4 : n * b ^ 2 ≤ β * (m * b ^ 2) := by
    have h1 : n * b ^ 2 ≤ m * b ^ 2 := by gcongr; exact hn ▸ min_le_right _ _
    have h2 : 1 * (m * b ^ 2) ≤ β * (m * b ^ 2) := by gcongr
    linarith
  have q5 : n / K ^ 2 * D ^ 2 ≤ n * (a ^ 2 + b ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hKd hn0.le
    linarith
  have q6 : 4 * ((U ^ 2 + V ^ 2) * κ * D ^ 2) ≤ n / (2 * K ^ 2) * D ^ 2 := by
    have h1 : 4 * (M * κ) = n / (2 * K ^ 2) := by rw [hκ]; field_simp; norm_num
    have h2 : (U ^ 2 + V ^ 2) * κ * D ^ 2 ≤ M * κ * D ^ 2 := by
      gcongr; rw [hM]; linarith
    rw [← h1]
    linarith
  have q7 : n / K ^ 2 = 2 * (n / (2 * K ^ 2)) := by field_simp
  rw [q7] at q5
  linarith

private theorem nsc_est (A : ℂ →L[ℝ] ℂ) (u v : ℂ →L[ℝ] ℝ) (l m : ℝ) (hl0 : 0 < l) (hm0 : 0 < m)
    (hu : ∀ d, u (A d) = l * u d) (hv' : ∀ d, v (A d) = -m * v d)
    (hind : ∀ d, u d = 0 → v d = 0 → d = 0) :
    ∃ c > 0, ∃ κ > 0,
      ∀ (Z : ℂ → ℂ) (p : ℂ) (R : ℝ),
        (∀ z ∈ closedBall p R, DifferentiableAt ℝ Z z ∧ ‖fderiv ℝ Z z - A‖ ≤ κ) →
        NscSad Z (closedBall p R) u v c ∧ NscSad Z (closedBall p R) u ((2 : ℝ) • v) c ∧
          NscSad Z (closedBall p R) ((2 : ℝ) • u) v c := by
  obtain ⟨K, hK, hKa⟩ := LinearMap.exists_antilipschitzWith ((u.prod v : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ)
    (LinearMap.ker_eq_bot'.2 fun d hd => by
      have h1 : (u d, v d) = 0 := hd
      exact hind d (congrArg Prod.fst h1) (congrArg Prod.snd h1))
  have hK0 : (0 : ℝ) < K := hK
  have hKd : ∀ d, ‖d‖ ^ 2 ≤ K ^ 2 * (u d ^ 2 + v d ^ 2) := by
    intro d
    have h1 := hKa.le_mul_dist d 0
    rw [dist_zero_right] at h1
    have h2 : dist (((u.prod v : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ) d)
        (((u.prod v : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ) 0) = max |u d| |v d| := by
      rw [map_zero, dist_zero_right]; rfl
    rw [h2] at h1
    have h3 : (max |u d| |v d|) ^ 2 ≤ u d ^ 2 + v d ^ 2 := by
      rcases max_cases |u d| |v d| with h | h <;> rw [h.1, sq_abs] <;>
        nlinarith [sq_nonneg (u d), sq_nonneg (v d)]
    calc ‖d‖ ^ 2 ≤ (K * max |u d| |v d|) ^ 2 := by gcongr
      _ = K ^ 2 * (max |u d| |v d|) ^ 2 := by ring
      _ ≤ _ := by gcongr
  set n := min l m with hn
  have hn0 : 0 < n := lt_min hl0 hm0
  set M := ‖u‖ ^ 2 + ‖v‖ ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨n / (2 * K ^ 2), by positivity, n / (8 * K ^ 2 * M), by positivity,
    fun Z p R hZ => ?_⟩
  have key : ∀ α β : ℝ, 1 ≤ α → α ≤ 4 → 1 ≤ β → β ≤ 4 → ∀ z ∈ closedBall p R, ∀ w ∈ closedBall p R,
      β * (v (z - w) * v (Z z - Z w)) - α * (u (z - w) * u (Z z - Z w)) ≤
        -(n / (2 * K ^ 2)) * ‖z - w‖ ^ 2 := by
    intro α β a1 a4 b1 b4 z hz w hw
    have hE := (convex_closedBall p R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := Z) (f' := fun x => fderiv ℝ Z x) (φ := A)
      (fun x hx => (hZ x hx).1.hasFDerivAt.hasFDerivWithinAt) (fun x hx => (hZ x hx).2) hw hz
    set d := z - w with hd
    set E := Z z - Z w - A d with hEd
    have hZE : Z z - Z w = A d + E := by rw [hEd]; abel
    rw [hZE, map_add, map_add, hu, hv']
    have hue : |u E| ≤ ‖u‖ * (n / (8 * K ^ 2 * M) * ‖d‖) := (u.le_opNorm E).trans (by gcongr)
    have hve : |v E| ≤ ‖v‖ * (n / (8 * K ^ 2 * M) * ‖d‖) := (v.le_opNorm E).trans (by gcongr)
    have hud : |u d| ≤ ‖u‖ * ‖d‖ := u.le_opNorm d
    have hvd : |v d| ≤ ‖v‖ * ‖d‖ := v.le_opNorm d
    have := nsc_alg l m K M _ α β ‖u‖ ‖v‖ ‖d‖ (u d) (v d) (u E) (v E) hl0 hm0 hK0 hM a1 a4 b1 b4
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) rfl hue hve hud hvd (hKd d)
    linarith
  refine ⟨fun z hz w hw => ?_, fun z hz w hw => ?_, fun z hz w hw => ?_⟩
  · have := key 1 1 le_rfl (by norm_num) le_rfl (by norm_num) z hz w hw
    linarith
  · have := key 1 4 le_rfl (by norm_num) (by norm_num) le_rfl z hz w hw
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    linarith
  · have := key 4 1 (by norm_num) le_rfl le_rfl (by norm_num) z hz w hw
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    linarith

private theorem nsc_C1 (A : ℂ →L[ℝ] ℂ) (hA : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ u v : ℂ →L[ℝ] ℝ, ∃ c > 0, ∃ κ > 0, u ≠ 0 ∧ v ≠ 0 ∧ (∀ d, u d = 0 → v d = 0 → d = 0) ∧
      ∀ (Z : ℂ → ℂ) (p : ℂ) (R : ℝ),
        (∀ z ∈ closedBall p R, DifferentiableAt ℝ Z z ∧ ‖fderiv ℝ Z z - A‖ ≤ κ) →
        NscSad Z (closedBall p R) u v c ∧ NscSad Z (closedBall p R) u ((2 : ℝ) • v) c ∧
          NscSad Z (closedBall p R) ((2 : ℝ) • u) v c := by
  rw [nsc_det] at hA
  set τ := (A 1).re + (A Complex.I).im with hτ
  set D := (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im with hD
  set s := √(τ ^ 2 - 4 * D) with hs
  have hs2 : s ^ 2 = τ ^ 2 - 4 * D := Real.sq_sqrt (by nlinarith [sq_nonneg τ])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have habs : |τ| < s := by
    apply abs_lt_of_sq_lt_sq _ hs0
    linarith
  obtain ⟨hs1, hs3⟩ := abs_lt.1 habs
  obtain ⟨u, hu0, hu⟩ := nsc_eigen A ((τ + s) / 2) (by rw [← hτ, ← hD]; linear_combination hs2 / 4)
  obtain ⟨v, hv0, hv⟩ := nsc_eigen A ((τ - s) / 2) (by rw [← hτ, ← hD]; linear_combination hs2 / 4)
  set l := (τ + s) / 2 with hl
  set m := (s - τ) / 2 with hm
  have hl0 : 0 < l := by rw [hl]; linarith
  have hm0 : 0 < m := by rw [hm]; linarith
  have hv' : ∀ d, v (A d) = -m * v d := fun d => by rw [hv, hm]; ring
  obtain ⟨c, hc, κ, hκ, h⟩ := nsc_est A u v l m hl0 hm0 hu hv' 
    (nsc_ind A u v l m (by linarith) hu0 hv0 hu hv')
  exact ⟨u, v, c, hc, κ, hκ, hu0, hv0, nsc_ind A u v l m (by linarith) hu0 hv0 hu hv', h⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Two solutions leaving `p` on the same side lie on one orbit. -/
private theorem nsc_D {Z : ℂ → ℂ} {N : Set ℂ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ} (hS : NscSad Z N u v c)
    (hc : 0 < c) {B : ℝ} (hB : ∀ z ∈ N, ∀ w ∈ N, ‖z - w‖ ≤ B) {z₁ z₂ : ℝ → ℂ} {p : ℂ}
    (h1 : ∀ t ≤ 0, z₁ t ∈ N ∧ HasDerivAt z₁ (Z (z₁ t)) t)
    (h2 : ∀ t ≤ 0, z₂ t ∈ N ∧ HasDerivAt z₂ (Z (z₂ t)) t)
    (l1 : Tendsto z₁ atBot (𝓝 p)) (hu2 : 0 < u (z₂ 0 - p))
    (hle : u (z₂ 0 - p) ≤ u (z₁ 0 - p)) : ∃ s ≤ 0, z₁ s = z₂ 0 := by
  have hcont : ContinuousOn (fun t => u (z₁ t - p)) (Iic 0) := fun t ht =>
    (u.continuous.continuousAt.comp ((h1 t ht).2.continuousAt.sub continuousAt_const)).continuousWithinAt
  have hlim : Tendsto (fun t => u (z₁ t - p)) atBot (𝓝 0) := by
    have := (u.continuous.tendsto (p - p)).comp (l1.sub_const p)
    rw [sub_self, map_zero] at this
    exact this
  obtain ⟨a, ha1, ha0⟩ := ((hlim.eventually (gt_mem_nhds hu2)).and (eventually_le_atBot 0)).exists
  obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc ha0 (hcont.mono fun t ht => ht.2)
    ⟨le_of_lt ha1, hle⟩
  refine ⟨s, hs.2, ?_⟩
  have hsh : ∀ t ≤ 0, z₁ (s + t) ∈ N ∧ HasDerivAt (fun t => z₁ (s + t)) (Z (z₁ (s + t))) t := by
    intro t ht
    have := h1 (s + t) (by linarith [hs.2])
    refine ⟨this.1, ?_⟩
    have h3 := this.2.scomp t ((hasDerivAt_id t).const_add s)
    simpa [Function.comp_def] using h3
  have := nsc_D0 hS hc hB hsh h2 (by
    have e : z₁ (s + 0) - z₂ 0 = (z₁ s - p) - (z₂ 0 - p) := by rw [add_zero]; ring
    rw [e, map_sub u]
    simp only at hsu
    rw [hsu, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _)
  simpa using this

private theorem nsc_ball {p : ℂ} {R : ℝ} : ∀ z ∈ closedBall p R, ∀ w ∈ closedBall p R, ‖z - w‖ ≤ 2 * R := by
  intro z hz w hw
  have h1 := mem_closedBall_iff_norm.1 hz
  have h2 := mem_closedBall_iff_norm.1 hw
  have : z - w = (z - p) - (w - p) := by ring
  rw [this]
  linarith [norm_sub_le (z - p) (w - p)]

/-- A forward orbit that starts in the expanding cone leaves the ball. -/
private theorem nsc_exit {X : ℂ → ℂ} {p : ℂ} {R : ℝ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ}
    (hS : NscSad X (closedBall p R) u v c) (hc : 0 < c) (hp : X p = 0) (hR : 0 ≤ R) {f : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (X (f t)) t) (hne : f 0 ≠ p)
    (hq : v (f 0 - p) ^ 2 ≤ u (f 0 - p) ^ 2) : ∃ t ≥ 0, R < ‖f t - p‖ := by
  by_contra h
  push_neg at h
  refine hne (nsc_D0 hS.neg hc nsc_ball (z₁ := fun t => f (-t)) (z₂ := fun _ => p)
    (fun t ht => ⟨mem_closedBall_iff_norm.2 (h (-t) (by linarith)), ?_⟩)
    (fun t _ => ⟨mem_closedBall_self hR, ?_⟩) (by simpa using hq) |> fun h => by simpa using h)
  · have := (hf (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  · simpa [hp] using hasDerivAt_const t p

/-- While in the ball, `v² - u²` decreases. -/
private theorem nsc_anti {X : ℂ → ℂ} {p : ℂ} {R : ℝ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ}
    (hS : NscSad X (closedBall p R) u v c) (hc : 0 < c) (hp : X p = 0) (hR : 0 ≤ R) {f : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (X (f t)) t) {I : Set ℝ} (hI : Convex ℝ I)
    (hN : ∀ t ∈ I, f t ∈ closedBall p R) :
    AntitoneOn (fun t => v (f t - p) ^ 2 - u (f t - p) ^ 2) I := by
  have hder := fun t => nsc_q_deriv u v (z₂ := fun _ => p) (hf t)
    (by simpa [hp] using hasDerivAt_const t p)
  refine antitoneOn_of_deriv_nonpos hI (fun t _ => (hder t).continuousAt.continuousWithinAt)
    (fun t _ => (hder t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hder t).deriv]
  have := hS _ (hN t (interior_subset ht)) p (mem_closedBall_self hR)
  have h2 : 0 ≤ c * ‖f t - p‖ ^ 2 := by positivity
  linarith

/-- First exit of an orbit from the expanding cone. -/
private theorem nsc_first {X : ℂ → ℂ} {p : ℂ} {R : ℝ} {u v : ℂ →L[ℝ] ℝ} {c : ℝ}
    (hS : NscSad X (closedBall p R) u v c) (hS2 : NscSad X (closedBall p R) u ((2 : ℝ) • v) c)
    (hc : 0 < c) (hp : X p = 0) (hR : 0 < R) {f : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (X (f t)) t) (h0 : ‖f 0 - p‖ < R)
    (hu : 0 < u (f 0 - p)) (hv : v (f 0 - p) = 0) :
    ∃ T > 0, ‖f T - p‖ = R ∧ ∀ s ∈ Icc 0 T, f s ∈ closedBall p R ∧ 0 ≤ u (f s - p) ∧
      (2 * v (f s - p)) ^ 2 ≤ u (f s - p) ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hne : f 0 ≠ p := fun h => by rw [h, sub_self, map_zero] at hu; exact lt_irrefl _ hu
  obtain ⟨t₀, ht0, ht1⟩ := nsc_exit hS hc hp hR.le hf hne (by rw [hv, zero_pow two_ne_zero]; exact sq_nonneg _)
  have hnc : Continuous fun t => ‖f t - p‖ := by fun_prop
  obtain ⟨T, hT, hmin⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hnc) :
    IsCompact (Icc 0 t₀ ∩ {t | R ≤ ‖f t - p‖})).exists_isLeast ⟨t₀, ⟨ht0, le_rfl⟩, ht1.le⟩
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hT.1.1 fun h => ?_
    have := hT.2
    rw [← h] at this
    exact absurd h0 (not_lt.2 this)
  have hlt : ∀ s ∈ Ico 0 T, ‖f s - p‖ < R := by
    intro s hs
    by_contra h
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hT.1.2⟩, not_lt.1 h⟩) (not_le.2 hs.2)
  have hTR : ‖f T - p‖ = R := by
    refine le_antisymm ?_ hT.2
    have : T ∈ closure (Ico 0 T) := by
      rw [closure_Ico hT0.ne]; exact ⟨hT0.le, le_rfl⟩
    exact closure_minimal (fun s hs => (hlt s hs).le) (isClosed_le hnc continuous_const) this
  have hN : ∀ s ∈ Icc 0 T, f s ∈ closedBall p R := by
    intro s hs
    rw [mem_closedBall_iff_norm]
    rcases hs.2.lt_or_eq with h | h
    · exact (hlt s ⟨hs.1, h⟩).le
    · rw [h, hTR]
  have hcone : ∀ s ∈ Icc 0 T, (2 * v (f s - p)) ^ 2 < u (f s - p) ^ 2 := by
    intro s hs
    have := nsc_anti hS2 hc hp hR.le hf (convex_Icc 0 T) hN ⟨le_rfl, hT0.le⟩ hs hs.1
    simp only [_root_.smul_apply, smul_eq_mul, hv, mul_zero] at this
    have h3 : 0 < u (f 0 - p) ^ 2 := by positivity
    linarith
  refine ⟨T, hT0, hTR, fun s hs => ⟨hN s hs, ?_, (hcone s hs).le⟩⟩
  by_contra h
  have huc : ContinuousOn (fun t => u (f t - p)) (Icc 0 s) := by fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hs.1 huc ⟨(not_le.1 h).le, hu.le⟩
  have := hcone x ⟨hx.1, hx.2.trans hs.2⟩
  simp only at hx0
  rw [hx0] at this
  nlinarith [sq_nonneg (2 * v (f x - p))]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem nsc_dir (u v : ℂ →L[ℝ] ℝ) (hu : u ≠ 0) (hind : ∀ d, u d = 0 → v d = 0 → d = 0) :
    ∃ d, v d = 0 ∧ 0 < u d := by
  have h1 : ∃ d, v d = 0 ∧ d ≠ 0 := by
    by_cases hv : v = 0
    · exact ⟨1, by simp [hv], one_ne_zero⟩
    · refine ⟨v 1 • Complex.I - v Complex.I • 1, ?_, fun h => hv ?_⟩
      · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      · have e1 : v 1 = 0 := by simpa using congrArg Complex.im h
        have e2 : v Complex.I = 0 := by simpa using congrArg Complex.re h
        refine ContinuousLinearMap.ext fun w => ?_
        have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
        rw [hw, map_add, map_smul, map_smul, e1, e2]
        simp
  obtain ⟨d, hd, hd0⟩ := h1
  rcases lt_trichotomy (u d) 0 with h | h | h
  · exact ⟨-d, by rw [map_neg, hd, neg_zero], by rw [map_neg]; linarith⟩
  · exact absurd (hind d h hd) hd0
  · exact ⟨d, hd, h⟩

/-- A backward orbit in the cone tends to the zero. -/
private theorem nsc_lim {X : ℂ → ℂ} {p : ℂ} {R : ℝ} {u v : ℂ →L[ℝ] ℝ} {c K : ℝ}
    (hS : NscSad X (closedBall p R) u v c) (hc : 0 < c) (hp : X p = 0) (hR : 0 ≤ R) {f : ℝ → ℂ}
    (hK : ∀ d, ‖d‖ ^ 2 ≤ K * (u d ^ 2 + v d ^ 2))
    (hf : ∀ t, HasDerivAt f (X (f t)) t) (hN : ∀ t ≤ 0, f t ∈ closedBall p R)
    (hcone : ∀ t ≤ 0, (2 * v (f t - p)) ^ 2 ≤ u (f t - p) ^ 2) :
    Tendsto f atBot (𝓝 p) := by
  have hder := fun t => nsc_q_deriv u v (z₂ := fun _ => p) (hf t)
    (by simpa [hp] using hasDerivAt_const t p)
  set q : ℝ → ℝ := fun t => v (f t - p) ^ 2 - u (f t - p) ^ 2 with hq
  set k := 2 * c / (‖u‖ ^ 2 + 1) with hk
  have hk0 : 0 < k := by positivity
  -- `q e^{-kt}` is antitone
  have hq0 : ∀ t ≤ 0, q t ≤ 0 := fun t ht => by
    have := hcone t ht
    simp only [hq]; nlinarith [sq_nonneg (v (f t - p))]
  have hE : ∀ t, HasDerivAt (fun t => q t * Real.exp (-(k * t)))
      ((2 * (v (f t - p) * v (X (f t) - X p) - u (f t - p) * u (X (f t) - X p))) *
        Real.exp (-(k * t)) + q t * (Real.exp (-(k * t)) * -k)) t := by
    intro t
    have h1 : HasDerivAt (fun t => -(k * t)) (-k) t :=
      (((hasDerivAt_id' t).const_mul k).neg).congr_deriv (by rw [mul_one])
    exact (hder t).mul h1.exp
  have hanti : AntitoneOn (fun t => q t * Real.exp (-(k * t))) (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun t _ => (hE t).continuousAt.continuousWithinAt)
      (fun t _ => (hE t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hE t).deriv]
    have ht0 : t ≤ 0 := mem_Iic.1 (interior_subset ht)
    have h1 := hS _ (hN t ht0) p (mem_closedBall_self hR)
    have h2 : u (f t - p) ^ 2 ≤ ‖u‖ ^ 2 * ‖f t - p‖ ^ 2 := by
      have := u.le_opNorm (f t - p)
      rw [Real.norm_eq_abs] at this
      calc u (f t - p) ^ 2 = |u (f t - p)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u‖ * ‖f t - p‖) ^ 2 := by gcongr
        _ = _ := by ring
    have h3 : k * -(q t) ≤ 2 * c * ‖f t - p‖ ^ 2 := by
      rw [hk, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h4 : -(q t) ≤ (‖u‖ ^ 2 + 1) * ‖f t - p‖ ^ 2 := by
        simp only [hq]; nlinarith [sq_nonneg (v (f t - p)), sq_nonneg ‖f t - p‖]
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * c)
      linarith
    have h5 : 2 * (v (f t - p) * v (X (f t) - X p) - u (f t - p) * u (X (f t) - X p)) - k * q t ≤ 0 := by
      linarith
    have h6 := mul_nonpos_of_nonpos_of_nonneg h5 (Real.exp_pos (-(k * t))).le
    linarith
  have hexp : Tendsto (fun t => K * (2 * (-(q 0) * Real.exp (k * t)))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => k * t) atBot atBot := tendsto_id.const_mul_atBot hk0
    have := ((Real.tendsto_exp_atBot.comp h1).const_mul (-(q 0))).const_mul 2 |>.const_mul K
    simpa using this
  have hsq : Tendsto (fun t => ‖f t - p‖ ^ 2) atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    have h1 := hanti ht (mem_Iic.2 le_rfl) ht
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : -(q t) ≤ -(q 0) * Real.exp (k * t) := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (k * t)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
      linarith
    have h4 := hcone t ht
    have h5 : u (f t - p) ^ 2 + v (f t - p) ^ 2 ≤ 2 * -(q t) := by
      simp only [hq]; nlinarith [sq_nonneg (v (f t - p))]
    have hK0 : 0 ≤ K := by
      by_contra hK0
      have := hK 1
      rw [norm_one] at this
      nlinarith [sq_nonneg (u 1), sq_nonneg (v 1), not_le.1 hK0]
    exact (hK _).trans (by gcongr; linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- Existence of a backward orbit in the ball on the side `u > 0`. -/
private theorem nsc_C2 {X : ℂ → ℂ} {ψ : ℝ → ℂ → ℂ} (hψ : Continuous fun q : ℝ × ℂ => ψ q.1 q.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψa : ∀ s t x, ψ s (ψ t x) = ψ (s + t) x)
    (hψd : ∀ t x, HasDerivAt (fun s => ψ s x) (X (ψ t x)) t) {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hp : X p = 0) (hfix : ∀ t, ψ t p = p) {u v : ℂ →L[ℝ] ℝ} {c K : ℝ}
    (hS : NscSad X (closedBall p R) u v c) (hS2 : NscSad X (closedBall p R) u ((2 : ℝ) • v) c)
    (hc : 0 < c) (hu : u ≠ 0) (hK : ∀ d, ‖d‖ ^ 2 ≤ K * (u d ^ 2 + v d ^ 2)) :
    ∃ w, 0 < u (w - p) ∧ (∀ t ≤ 0, ψ t w ∈ closedBall p R) ∧
      Tendsto (fun t => ψ t w) atBot (𝓝 p) := by
  have hind : ∀ d, u d = 0 → v d = 0 → d = 0 := by
    intro d h1 h2
    have := hK d
    rw [h1, h2] at this
    have h3 : ‖d‖ ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
    simpa using h3
  obtain ⟨d, hvd, hud⟩ := nsc_dir u v hu hind
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 fun h => by rw [h, map_zero] at hud; exact lt_irrefl _ hud
  set a : ℕ → ℝ := fun n => R / (2 * ‖d‖) * (1 / ((n : ℝ) + 1)) with ha
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have hal : Tendsto a atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / (2 * ‖d‖))
    rw [mul_zero] at this
    exact this
  set z : ℕ → ℂ := fun n => p + a n • d with hz
  have hzl : Tendsto z atTop (𝓝 p) := by
    have := (hal.smul_const d).const_add p
    rw [zero_smul, add_zero] at this
    exact this
  have hzp : ∀ n, z n - p = a n • d := fun n => by simp only [hz]; ring
  have hfirst : ∀ n, ∃ T > 0, ‖ψ T (z n) - p‖ = R ∧ ∀ s ∈ Icc 0 T, ψ s (z n) ∈ closedBall p R ∧
      0 ≤ u (ψ s (z n) - p) ∧ (2 * v (ψ s (z n) - p)) ^ 2 ≤ u (ψ s (z n) - p) ^ 2 := by
    intro n
    refine nsc_first hS hS2 hc hp hR (fun t => hψd t (z n)) ?_ ?_ ?_
    · rw [hψ0, hzp, norm_smul, Real.norm_eq_abs, abs_of_pos (ha0 n)]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc a n * ‖d‖ ≤ R / (2 * ‖d‖) * 1 * ‖d‖ := by simp only [ha]; gcongr
        _ = R / 2 := by field_simp
        _ < R := by linarith
    · rw [hψ0, hzp, map_smul, smul_eq_mul]; exact mul_pos (ha0 n) hud
    · rw [hψ0, hzp, map_smul, hvd, smul_zero]
  choose T hT0 hTR hTc using hfirst
  have hTl : ∀ s, 0 ≤ s → ∀ᶠ n in atTop, s < T n := by
    intro s hs
    have h1 : ∀ᶠ y in 𝓝 p, ∀ t ∈ Icc 0 s, ‖ψ t y - p‖ < R := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc1 : Continuous fun q : ℂ × ℝ => ‖ψ q.2 q.1 - p‖ :=
        ((hψ.comp (continuous_snd.prodMk continuous_fst)).sub continuous_const).norm
      exact hc1.continuousAt.eventually_lt continuousAt_const (by simpa [hfix] using hR)
    filter_upwards [hzl.eventually h1] with n hn
    by_contra h
    exact absurd (hTR n) (hn _ ⟨(hT0 n).le, not_lt.1 h⟩).ne
  obtain ⟨w, hw, φ, hφ, hφl⟩ := (isCompact_sphere p R).tendsto_subseq
    (x := fun n => ψ (T n) (z n)) fun n => mem_sphere_iff_norm.2 (hTR n)
  have hlim : ∀ t ≤ 0, Tendsto (fun n => ψ (t + T (φ n)) (z (φ n))) atTop (𝓝 (ψ t w)) := by
    intro t _
    have hc1 : Continuous fun y => ψ t y := hψ.comp (continuous_const.prodMk continuous_id)
    refine ((hc1.tendsto w).comp hφl).congr fun n => ?_
    exact hψa _ _ _
  have hprop : ∀ t ≤ 0, ψ t w ∈ closedBall p R ∧ 0 ≤ u (ψ t w - p) ∧
      (2 * v (ψ t w - p)) ^ 2 ≤ u (ψ t w - p) ^ 2 := by
    intro t ht
    have hcu : Continuous fun y : ℂ => u (y - p) := by fun_prop
    have hcv : Continuous fun y : ℂ => (2 * v (y - p)) ^ 2 := by fun_prop
    have hcl : IsClosed {y : ℂ | y ∈ closedBall p R ∧ 0 ≤ u (y - p) ∧
        (2 * v (y - p)) ^ 2 ≤ u (y - p) ^ 2} :=
      isClosed_closedBall.inter ((isClosed_le continuous_const hcu).inter
        (isClosed_le hcv (hcu.pow 2)))
    refine hcl.mem_of_tendsto (hlim t ht) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hTl (-t) (by linarith))] with n hn
    exact hTc _ _ ⟨by linarith, by linarith⟩
  refine ⟨w, ?_, fun t ht => (hprop t ht).1, nsc_lim hS hc hp hR.le hK (fun t => hψd t w)
    (fun t ht => (hprop t ht).1) fun t ht => (hprop t ht).2.2⟩
  have h0 := hprop 0 le_rfl
  rw [hψ0] at h0
  refine lt_of_le_of_ne h0.2.1 fun h => ?_
  have h1 : v (w - p) = 0 := by
    have := h0.2.2
    rw [← h] at this
    nlinarith [sq_nonneg (v (w - p))]
  have h2 := hind _ h.symm h1
  have h3 := mem_sphere_iff_norm.1 hw
  rw [h2, norm_zero] at h3
  exact hR.ne h3

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

private theorem nsc_compact {γ : ℝ → ℂ} {p : ℂ} (hγ : Continuous γ) (hl : Tendsto γ atBot (𝓝 p)) :
    IsCompact (insert p (γ '' Iic 0)) := by
  have h1 : Tendsto (fun t : ℝ => γ (-|t|)) (cocompact ℝ) (𝓝 p) :=
    hl.comp (tendsto_neg_atTop_atBot.comp (tendsto_norm_cocompact_atTop (E := ℝ)))
  have h2 := h1.isCompact_insert_range_of_cocompact (hγ.comp (by fun_prop))
  have h3 : range (fun t : ℝ => γ (-|t|)) = γ '' Iic 0 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-|t|, by simp, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_neg]⟩
  rwa [h3] at h2

/-- One side: a solution leaving `p` on the side `u > 0` runs along the arc `γ`. -/
private theorem nsc_side {Z : ℂ → ℂ} {L : ℝ≥0} (hZ : LipschitzWith L Z) {p : ℂ} {R : ℝ}
    {u v : ℂ →L[ℝ] ℝ} {c : ℝ} (hS : NscSad Z (closedBall p R) u v c) (hc : 0 < c)
    {γ σ : ℝ → ℂ} (hγN : ∀ t ≤ 0, γ t ∈ closedBall p R) (hγ : ∀ t ≤ 0, HasDerivAt γ (Z (γ t)) t)
    (hγl : Tendsto γ atBot (𝓝 p)) (hγu : 0 < u (γ 0 - p))
    (hσ : ∀ t, HasDerivAt σ (Z (σ t)) t) (hσl : Tendsto σ atBot (𝓝 p)) {T₀ : ℝ}
    (hσN : ∀ t ≤ T₀, σ t ∈ closedBall p R) (hσu : 0 < u (σ T₀ - p)) :
    ∃ t₁, ∀ t ≤ 0, σ (t₁ + t) = γ t := by
  have key : ∀ t₁ s, s ≤ 0 → σ (t₁ + s) = γ s → ∀ t ≤ 0, σ (t₁ + t) = γ t := by
    intro t₁ s hs h t ht
    exact nsc_uniq hZ (a := min t s) (b := 0) ⟨min_le_right _ _, hs⟩
      (fun x _ => nsc_shift hσ t₁ x) (fun x hx => hγ x hx.2) h t ⟨min_le_left _ _, ht⟩
  have h1 : ∀ t ≤ 0, σ (T₀ + t) ∈ closedBall p R ∧
      HasDerivAt (fun t => σ (T₀ + t)) (Z (σ (T₀ + t))) t := fun t ht =>
    ⟨hσN _ (by linarith), nsc_shift hσ T₀ t⟩
  have h2 : ∀ t ≤ 0, γ t ∈ closedBall p R ∧ HasDerivAt γ (Z (γ t)) t := fun t ht =>
    ⟨hγN t ht, hγ t ht⟩
  have l1 : Tendsto (fun t => σ (T₀ + t)) atBot (𝓝 p) :=
    hσl.comp (tendsto_atBot_add_const_left _ _ tendsto_id)
  rcases le_total (u (γ 0 - p)) (u (σ (T₀ + 0) - p)) with h | h
  · obtain ⟨s, hs, hsγ⟩ := nsc_D hS hc nsc_ball h1 h2 l1 hγu h
    exact ⟨T₀ + s, key _ 0 le_rfl (by rw [add_zero]; exact hsγ)⟩
  · obtain ⟨s, hs, hsγ⟩ := nsc_D hS hc nsc_ball h2 h1 hγl (by simpa using hσu) h
    refine ⟨T₀ - s, key _ s hs ?_⟩
    rw [sub_add_cancel, hsγ, add_zero]

private theorem nsc_half {X : ℂ → ℂ} {ψ : ℝ → ℂ → ℂ} (hψ : Continuous fun q : ℝ × ℂ => ψ q.1 q.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψa : ∀ s t x, ψ s (ψ t x) = ψ (s + t) x)
    (hψd : ∀ t x, HasDerivAt (fun s => ψ s x) (X (ψ t x)) t) {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hp : X p = 0) (hfix : ∀ t, ψ t p = p) {u v : ℂ →L[ℝ] ℝ} {c K : ℝ}
    (hS : NscSad X (closedBall p R) u v c) (hS2 : NscSad X (closedBall p R) u ((2 : ℝ) • v) c)
    (hc : 0 < c) (hu : u ≠ 0) (hK : ∀ d, ‖d‖ ^ 2 ≤ K * (u d ^ 2 + v d ^ 2)) :
    ∃ (C : Set ℂ) (w₁ w₂ : ℂ), IsCompact C ∧ C ⊆ ball p R ∧ p ∈ C ∧ w₁ ∈ C ∧ w₂ ∈ C ∧ w₁ ≠ p ∧ w₂ ≠ p ∧
      ∀ (Z : ℂ → ℂ) (L : ℝ≥0), LipschitzWith L Z → Z p = 0 → (∀ z ∈ C, Z z = X z) →
        NscSad Z (closedBall p R) u v c → ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (Z (σ t)) t) →
          Tendsto σ atBot (𝓝 p) → σ 0 ≠ p →
          ∃ t₁, (σ t₁ = w₁ ∨ σ t₁ = w₂) ∧ ∀ t ≤ t₁, σ t ∈ C := by
  have hR2 : closedBall p (R / 2) ⊆ closedBall p R := closedBall_subset_closedBall (by linarith)
  obtain ⟨w₁, h1u, h1N, h1l⟩ := nsc_C2 hψ hψ0 hψa hψd (half_pos hR) hp hfix (hS.mono hR2)
    (hS2.mono hR2) hc hu hK
  obtain ⟨w₂, h2u, h2N, h2l⟩ := nsc_C2 (u := -u) hψ hψ0 hψa hψd (half_pos hR) hp hfix
    (hS.neg_left.mono hR2) (hS2.neg_left.mono hR2) hc (neg_ne_zero.2 hu)
    (fun d => by simpa using hK d)
  have hne : ∀ (u' : ℂ →L[ℝ] ℝ) w, 0 < u' (w - p) → w ≠ p := fun u' w h h' => by
    rw [h', sub_self, map_zero] at h; exact lt_irrefl _ h
  have hsm : closedBall p (R / 2) ⊆ ball p R := closedBall_subset_ball (by linarith)
  have hcont : ∀ w, Continuous fun t => ψ t w := fun w =>
    continuous_iff_continuousAt.2 fun t => (hψd t w).continuousAt
  refine ⟨insert p ((fun t => ψ t w₁) '' Iic 0) ∪ insert p ((fun t => ψ t w₂) '' Iic 0), w₁, w₂,
    (nsc_compact (hcont _) h1l).union (nsc_compact (hcont _) h2l), ?_,
    Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨0, mem_Iic.2 le_rfl, hψ0 _⟩),
    Or.inr (Or.inr ⟨0, mem_Iic.2 le_rfl, hψ0 _⟩), hne _ _ h1u, hne _ _ h2u, ?_⟩
  · refine union_subset (insert_subset (mem_ball_self hR) ?_) (insert_subset (mem_ball_self hR) ?_)
    · rintro _ ⟨t, ht, rfl⟩; exact hsm (h1N t ht)
    · rintro _ ⟨t, ht, rfl⟩; exact hsm (h2N t ht)
  intro Z L hZ hZp hZX hSZ σ hσ hσl hσ0
  have hσne : ∀ t, σ t ≠ p := by
    intro t h
    refine hσ0 (nsc_uniq hZ (a := min t 0) (b := max t 0) (g := fun _ => p)
      ⟨min_le_left _ _, le_max_left _ _⟩ (fun x _ => hσ x)
      (fun x _ => by simpa [hZp] using hasDerivAt_const x p) h 0 ⟨min_le_right _ _, le_max_right _ _⟩)
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hσl.eventually (closedBall_mem_nhds p hR))
  have hu0 : u (σ T₀ - p) ≠ 0 := by
    intro h
    have h9 := nsc_D0 hSZ hc nsc_ball (z₁ := fun t => σ (T₀ + t)) (z₂ := fun _ => p)
      (fun t ht => ⟨hT₀ _ (by linarith), nsc_shift hσ T₀ t⟩)
      (fun t _ => ⟨mem_closedBall_self hR.le, by simpa [hZp] using hasDerivAt_const t p⟩)
      (by rw [add_zero, h, zero_pow two_ne_zero]; exact sq_nonneg _)
    rw [add_zero] at h9
    exact hσne T₀ h9
  rcases lt_or_gt_of_ne hu0 with h | h
  · obtain ⟨t₁, ht₁⟩ := nsc_side hZ hSZ.neg_left hc (γ := fun t => ψ t w₂) (fun t ht => hR2 (h2N t ht))
      (fun t ht => by rw [hZX _ (Or.inr (Or.inr ⟨t, ht, rfl⟩))]; exact hψd t w₂) h2l
      (by simpa only [hψ0] using h2u) hσ hσl hT₀ (by simpa using h)
    refine ⟨t₁, Or.inr (by simpa [hψ0] using ht₁ 0 le_rfl), fun t ht => Or.inr (Or.inr ?_)⟩
    exact ⟨t - t₁, by simpa using ht, (ht₁ _ (by linarith)).symm.trans (by congr 1; ring)⟩
  · obtain ⟨t₁, ht₁⟩ := nsc_side hZ hSZ hc (γ := fun t => ψ t w₁) (fun t ht => hR2 (h1N t ht))
      (fun t ht => by rw [hZX _ (Or.inl (Or.inr ⟨t, ht, rfl⟩))]; exact hψd t w₁) h1l
      (by simpa only [hψ0] using h1u) hσ hσl hT₀ h
    refine ⟨t₁, Or.inl (by simpa [hψ0] using ht₁ 0 le_rfl), fun t ht => Or.inl (Or.inr ?_)⟩
    exact ⟨t - t₁, by simpa using ht, (ht₁ _ (by linarith)).symm.trans (by congr 1; ring)⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

private theorem nsc_K (u v : ℂ →L[ℝ] ℝ) (hind : ∀ d, u d = 0 → v d = 0 → d = 0) :
    ∃ K : ℝ, ∀ d, ‖d‖ ^ 2 ≤ K * (u d ^ 2 + v d ^ 2) := by
  obtain ⟨K, hK, hKa⟩ := LinearMap.exists_antilipschitzWith ((u.prod v : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ)
    (LinearMap.ker_eq_bot'.2 fun d hd => by
      have h1 : (u d, v d) = 0 := hd
      exact hind d (congrArg Prod.fst h1) (congrArg Prod.snd h1))
  refine ⟨K ^ 2, fun d => ?_⟩
  have h1 := hKa.le_mul_dist d 0
  rw [dist_zero_right] at h1
  have h2 : dist (((u.prod v : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ) d)
      (((u.prod v : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ) 0) = max |u d| |v d| := by
    rw [map_zero, dist_zero_right]; rfl
  rw [h2] at h1
  have h3 : (max |u d| |v d|) ^ 2 ≤ u d ^ 2 + v d ^ 2 := by
    rcases max_cases |u d| |v d| with h | h <;> rw [h.1, sq_abs] <;>
      nlinarith [sq_nonneg (u d), sq_nonneg (v d)]
  calc ‖d‖ ^ 2 ≤ (K * max |u d| |v d|) ^ 2 := by gcongr
    _ = K ^ 2 * (max |u d| |v d|) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Local separatrices of a planar saddle that persist under perturbations vanishing on them. -/
private theorem exists_local_separatrices_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXs : HasCompactSupport X)
    (p : ℂ) (hp : X p = 0) (hdet : LinearMap.det (fderiv ℝ X p : ℂ →ₗ[ℝ] ℂ) < 0)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ R > 0, R < R₀ ∧ ∃ κ > 0, ∃ C W : Set ℂ, IsCompact C ∧ C ⊆ ball p R ∧ p ∈ C ∧ W ⊆ C ∧
      W.Finite ∧ p ∉ W ∧
      ∀ Z : ℂ → ℂ, Differentiable ℝ Z → (∃ L : ℝ≥0, LipschitzWith L Z) → Z p = 0 →
        (∀ z ∈ C, Z z = X z) →
        (∀ z ∈ closedBall p R, ‖fderiv ℝ Z z - fderiv ℝ X z‖ ≤ κ) →
        (∀ z ∈ closedBall p R, Z z = 0 → z = p) ∧
        ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (Z (σ t)) t) → σ 0 ≠ p →
          (Tendsto σ atBot (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≤ t₁, σ t ∈ C) ∧
          (Tendsto σ atTop (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≥ t₁, σ t ∈ C) ∧
          ∃ t, σ t ∉ closedBall p R := by
  obtain ⟨u, v, c, hc, κ, hκ, hu, hv, hind, hC1⟩ := nsc_C1 (fderiv ℝ X p) hdet
  obtain ⟨K, hK⟩ := nsc_K u v hind
  have hXd : Differentiable ℝ X := hX.differentiable (by simp)
  have hDc : Continuous (fderiv ℝ X) := hX.continuous_fderiv (by simp)
  obtain ⟨R₁, hR₁, hR₁b⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hDc.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using half_pos hκ : ‖fderiv ℝ X p - fderiv ℝ X p‖ < κ / 2))
  set R := min R₁ (R₀ / 2) with hRd
  have hR : 0 < R := lt_min hR₁ (half_pos hR₀)
  have hXκ : ∀ z ∈ closedBall p R, ‖fderiv ℝ X z - fderiv ℝ X p‖ ≤ κ / 2 := fun z hz =>
    (hR₁b (closedBall_subset_closedBall (min_le_left _ _) hz)).le
  obtain ⟨S1, S2, S3⟩ := hC1 X p R fun z hz => ⟨hXd z, (hXκ z hz).trans (by linarith)⟩
  obtain ⟨ψ, hψ, hψ0, hψa, hψd, -, -⟩ :=
    FlowCalculus.exists_smooth_flow_of_compact_support X hX
      ⟨tsupport X, hXs, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
  obtain ⟨LX, hLX⟩ := hX.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hXs (by simp)
  have hfix : ∀ t, ψ t p = p := fun t =>
    nsc_uniq hLX (a := min t 0) (b := max t 0) (g := fun _ => p) (s := 0)
      ⟨min_le_right _ _, le_max_right _ _⟩ (fun x _ => hψd x p)
      (fun x _ => by simpa [hp] using hasDerivAt_const x p) (hψ0 p) t
      ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C₁, w₁, w₂, hC₁, hC₁R, hpC, hw1, hw2, h1, h2, H1⟩ := nsc_half hψ.continuous hψ0 hψa hψd hR hp hfix S1 S2 hc hu hK
  obtain ⟨C₂, w₃, w₄, hC₂, hC₂R, -, hw3, hw4, h3, h4, H2⟩ := nsc_half (X := fun z => -X z)
    (ψ := fun t x => ψ (-t) x) (hψ.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℂ => (-q.1, q.2)))
    (fun x => by simp [hψ0]) (fun s t x => by rw [hψa]; congr 1; ring)
    (fun t x => by simpa [Function.comp_def] using (hψd (-t) x).scomp t (hasDerivAt_neg t))
    hR (by simp [hp]) (fun t => hfix _) S1.neg S3.neg hc hv
    (fun d => (hK d).trans_eq (by ring))
  refine ⟨R, hR, (min_le_right _ _).trans_lt (by linarith), κ / 2, half_pos hκ, C₁ ∪ C₂,
    {w₁, w₂, w₃, w₄}, hC₁.union hC₂, union_subset hC₁R hC₂R,
    Or.inl hpC, by
      rintro w (rfl | rfl | rfl | rfl)
      exacts [Or.inl hw1, Or.inl hw2, Or.inr hw3, Or.inr hw4], by simp, by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩, ?_⟩
  rintro Z hZd ⟨L, hZL⟩ hZp hZX hZκ
  obtain ⟨T1, -, -⟩ := hC1 Z p R fun z hz => ⟨hZd z, by
    calc ‖fderiv ℝ Z z - fderiv ℝ X p‖ = ‖(fderiv ℝ Z z - fderiv ℝ X z) + (fderiv ℝ X z - fderiv ℝ X p)‖ := by
          congr 1; abel
      _ ≤ κ / 2 + κ / 2 := (norm_add_le _ _).trans (add_le_add (hZκ z hz) (hXκ z hz))
      _ = κ := by ring⟩
  refine ⟨fun z hz h => ?_, fun σ hσ hσ0 => ⟨fun hl => ?_, fun hl => ?_, ?_⟩⟩
  · have := T1 z hz p (mem_closedBall_self hR.le)
    rw [h, hZp, sub_self, map_zero, map_zero, mul_zero, mul_zero, sub_self] at this
    have h5 : ‖z - p‖ = 0 := by
      by_contra h6
      have : 0 < ‖z - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h6)
      have : 0 < c * ‖z - p‖ ^ 2 := by positivity
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  · obtain ⟨t₁, h5, h6⟩ := H1 Z L hZL hZp (fun z hz => hZX z (Or.inl hz)) T1 σ hσ hl hσ0
    exact ⟨t₁, by rcases h5 with h | h <;> simp [h], fun t ht => Or.inl (h6 t ht)⟩
  · obtain ⟨t₁, h5, h6⟩ := H2 (fun z => -Z z) L hZL.neg (by simp [hZp])
      (fun z hz => by rw [hZX z (Or.inr hz)]) T1.neg (fun t => σ (-t))
      (fun t => by simpa [Function.comp_def] using (hσ (-t)).scomp t (hasDerivAt_neg t))
      (hl.comp tendsto_neg_atBot_atTop) (by simpa using hσ0)
    exact ⟨-t₁, by rcases h5 with h | h <;> simp [h], fun t ht => Or.inr (by
      simpa using h6 (-t) (by linarith))⟩
  · by_contra h
    push_neg at h
    rcases le_total (u (σ 0 - p) ^ 2) (v (σ 0 - p) ^ 2) with h5 | h5
    · exact hσ0 (nsc_D0 T1 hc nsc_ball (z₂ := fun _ => p) (fun t _ => ⟨h t, hσ t⟩)
        (fun t _ => ⟨mem_closedBall_self hR.le, by simpa [hZp] using hasDerivAt_const t p⟩) h5)
    · obtain ⟨t, -, ht⟩ := nsc_exit T1 hc hZp hR.le hσ hσ0 h5
      exact absurd (mem_closedBall_iff_norm.1 (h t)) (not_le.2 ht)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXs : HasCompactSupport X)
    (p : ℂ) (hp : X p = 0) (hdet : LinearMap.det (fderiv ℝ X p : ℂ →ₗ[ℝ] ℂ) < 0)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ R > 0, R < R₀ ∧ ∃ κ > 0, ∃ C W : Set ℂ, IsCompact C ∧ C ⊆ ball p R ∧ p ∈ C ∧ W ⊆ C ∧
      W.Finite ∧ p ∉ W ∧
      ∀ Z : ℂ → ℂ, Differentiable ℝ Z → (∃ L : ℝ≥0, LipschitzWith L Z) → Z p = 0 →
        (∀ z ∈ C, Z z = X z) →
        (∀ z ∈ closedBall p R, ‖fderiv ℝ Z z - fderiv ℝ X z‖ ≤ κ) →
        (∀ z ∈ closedBall p R, Z z = 0 → z = p) ∧
        ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (Z (σ t)) t) → σ 0 ≠ p →
          (Tendsto σ atBot (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≤ t₁, σ t ∈ C) ∧
          (Tendsto σ atTop (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≥ t₁, σ t ∈ C) ∧
          ∃ t, σ t ∉ closedBall p R :=
  exists_local_separatrices_aux X hX hXs p hp hdet R₀ hR₀

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

/-- Local separatrices of a planar saddle that persist under perturbation. Let `X` be a smooth compactly supported vector
field on `ℂ` with `X p = 0` and `det DX(p) < 0`, and let `R₀ > 0`. There are `0 < R < R₀`, `κ > 0`, a compact set `C ∋ p` in the
open ball `B(p, R)` and a finite set `W ⊆ C \ {p}` such that the following holds for every differentiable, globally Lipschitz
field `Z` that vanishes at `p`, equals `X` on `C` and satisfies `|DZ - DX| ≤ κ` on the closed ball. The only zero of `Z` in the
closed ball is `p`. A solution `σ : ℝ → ℂ` of `σ' = Z(σ)` with `σ(0) ≠ p` leaves the closed ball at some time; if it tends to `p` at
`-∞`, it passes through a point of `W` and stays in `C` before that; if it tends to `p` at `+∞`, it passes through a point of `W` and
stays in `C` after that. -/
theorem exists_local_separatrices (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXs : HasCompactSupport X)
    (p : ℂ) (hp : X p = 0) (hdet : LinearMap.det (fderiv ℝ X p : ℂ →ₗ[ℝ] ℂ) < 0)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ R > 0, R < R₀ ∧ ∃ κ > 0, ∃ C W : Set ℂ, IsCompact C ∧ C ⊆ ball p R ∧ p ∈ C ∧ W ⊆ C ∧
      W.Finite ∧ p ∉ W ∧
      ∀ Z : ℂ → ℂ, Differentiable ℝ Z → (∃ L : ℝ≥0, LipschitzWith L Z) → Z p = 0 →
        (∀ z ∈ C, Z z = X z) →
        (∀ z ∈ closedBall p R, ‖fderiv ℝ Z z - fderiv ℝ X z‖ ≤ κ) →
        (∀ z ∈ closedBall p R, Z z = 0 → z = p) ∧
        ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (Z (σ t)) t) → σ 0 ≠ p →
          (Tendsto σ atBot (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≤ t₁, σ t ∈ C) ∧
          (Tendsto σ atTop (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≥ t₁, σ t ∈ C) ∧
          ∃ t, σ t ∉ closedBall p R := by
  first
  | exact _root_.solution X hX hXs p hp hdet R₀ hR₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
