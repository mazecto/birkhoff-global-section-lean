import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface

section




namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

namespace CJP

/-- A smooth function equal to `1/s` for `s ≥ c`. -/
private lemma cut_inv (c : ℝ) (hc : 0 < c) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s, c ≤ s → g s = s⁻¹ := by
  refine ⟨fun s => Real.smoothTransition (2 * s / c - 1) * s⁻¹, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s < c / 2
    · have : (fun s => Real.smoothTransition (2 * s / c - 1) * s⁻¹) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
        have ht' : t < c / 2 := ht
        rw [sub_nonpos, div_le_one hc]; linarith
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hs0 : s ≠ 0 := by intro h; subst h; exact hs (by positivity)
      refine ContDiffAt.mul ?_ (contDiffAt_inv ℝ hs0)
      exact (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const c).sub contDiff_const)).contDiffAt
  · intro s hs
    show Real.smoothTransition (2 * s / c - 1) * s⁻¹ = s⁻¹
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith

/-- A smooth function equal to `1/√s` for `s ≥ 1/2`. -/
private lemma cut_inv_sqrt : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s, 1 / 2 ≤ s → g s = (√s)⁻¹ := by
  refine ⟨fun s => Real.smoothTransition (4 * s - 1) * (√s)⁻¹, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s < 1 / 4
    · have : (fun s => Real.smoothTransition (4 * s - 1) * (√s)⁻¹) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        have ht' : t < 1 / 4 := ht
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hs0 : 0 < s := by linarith
      refine ContDiffAt.mul ?_ ((Real.contDiffAt_sqrt hs0.ne').inv (Real.sqrt_pos.2 hs0).ne')
      exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
  · intro s hs
    show Real.smoothTransition (4 * s - 1) * (√s)⁻¹ = (√s)⁻¹
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma om (u v : V 1) :
    omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  simp [omega0, dot, j0, Fin.sum_univ_four]; ring

private lemma om_lin (E F : V 1) (h : omega0 E F = 1) (p q r s : ℝ) :
    omega0 (p • E + q • F) (r • E + s • F) = p * s - q * r := by
  simp only [om, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (p * s - q * r) * h

/-- Matrix form of a compatible structure on a symplectic frame. -/
private lemma mat {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {x E F : V 1}
    (hx : x ∈ energySurface H) (hE : IsInXi H x E) (hF : IsInXi H x F) (hEF : omega0 E F = 1)
    (hsp : ∀ v, IsInXi H x v → ∃ p q : ℝ, v = p • E + q • F) :
    ∃ a b c : ℝ, 0 < b ∧ a ^ 2 + b * c = -1 ∧ J x E = a • E + b • F ∧ J x F = c • E + (-a) • F := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ.2 x hx E F hE hF
  obtain ⟨h5, h6, h7, -⟩ := hJ.2 x hx F E hF hE
  obtain ⟨a, b, hab⟩ := hsp _ h1
  obtain ⟨c, d, hcd⟩ := hsp _ h5
  have hE0 : E ≠ 0 := by rintro rfl; simp [om] at hEF
  have hb : 0 < b := by
    have := h3 hE0
    rw [hab] at this
    have e := om_lin E F hEF 1 0 a b
    simp only [one_smul, zero_smul, add_zero] at e
    rw [e] at this; linarith
  have hJJ : (a * a + b * c) • E + (a * b + b * d) • F = -E := by
    rw [← h2, hab, map_add, map_smul, map_smul, hab, hcd]
    module
  have k1 := congrArg (fun v => omega0 v F) hJJ
  have k2 := congrArg (fun v => omega0 E v) hJJ
  have e1 := om_lin E F hEF (a * a + b * c) (a * b + b * d) 0 1
  have e2 := om_lin E F hEF 1 0 (a * a + b * c) (a * b + b * d)
  have e3 := om_lin E F hEF (-1) 0 0 1
  have e4 := om_lin E F hEF 1 0 (-1) 0
  simp only [one_smul, zero_smul, add_zero, zero_add, neg_smul] at e1 e2 e3 e4 k1 k2
  rw [e1, e3] at k1
  rw [e2, e4] at k2
  have hd : d = -a := by
    have : b * (a + d) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb.ne'
    · linarith
  exact ⟨a, b, c, hb, by linarith, hab, by rw [hcd, hd]⟩

private def q1 (x : V 1) : V 1 := HryniewiczCriterion.quatQ1 x
private def q2 (x : V 1) : V 1 := HryniewiczCriterion.quatQ2 x

private lemma cd_q1 : ContDiff ℝ ∞ q1 := by
  refine contDiff_pi.2 fun i => ?_
  have h := fun j : Fin 4 => contDiff_apply ℝ ℝ (n := ∞) (j : Fin (2 * (1 + 1)))
  fin_cases i <;> simp [q1, HryniewiczCriterion.quatQ1] <;>
    first | exact h _ | exact (h _).neg

private lemma cd_q2 : ContDiff ℝ ∞ q2 := by
  refine contDiff_pi.2 fun i => ?_
  have h := fun j : Fin 4 => contDiff_apply ℝ ℝ (n := ∞) (j : Fin (2 * (1 + 1)))
  fin_cases i <;> simp [q2, HryniewiczCriterion.quatQ2] <;>
    first | exact h _ | exact (h _).neg

/-- The projected vector `q y - (dH(q y) / dH y) y`, with the cutoff inverse `g`. -/
private noncomputable def W (H : V 1 → ℝ) (g : ℝ → ℝ) (q : V 1 → V 1) (y : V 1) : V 1 :=
  q y - (fderiv ℝ H y (q y) * g (fderiv ℝ H y y)) • y

private lemma cd_W {H : V 1 → ℝ} (hH : ContDiff ℝ ∞ H) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {q : V 1 → V 1}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (W H g q) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)
  exact hq.sub (((hd.clm_apply hq).mul (hg.comp (hd.clm_apply contDiff_id))).smul contDiff_id)

private lemma cd_om {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V 1}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun y => omega0 (f y) (g y)) := by
  have hfi := fun i => contDiff_pi.1 hf i
  have hgi := fun i => contDiff_pi.1 hg i
  simp only [om]
  exact ((((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).add ((hfi 2).mul (hgi 3))).sub
    ((hfi 3).mul (hgi 2))

/-- Uniform lower bounds on the level. -/
private lemma lower (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ c, 0 < c ∧ ∀ x ∈ energySurface H, c ≤ dot x x ∧ c ≤ fderiv ℝ H x x := by
  have hK := isCompact_energySurface H hH
  have hd : Continuous (fderiv ℝ H) := hH.1.continuous_fderiv (by simp)
  have hpos : ∀ x ∈ energySurface H, 0 < min (dot x x) (fderiv ℝ H x x) := by
    intro x hx
    refine lt_min ?_ (hH.2.2 x hx)
    have hx0 : x ≠ 0 := by
      rintro rfl; have := hH.2.2 0 hx; simp at this
    have : ∃ i, x i ≠ 0 := by
      by_contra h; push_neg at h; exact hx0 (funext h)
    obtain ⟨i, hi⟩ := this
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have hc : Continuous fun x : V 1 => min (dot x x) (fderiv ℝ H x x) := by
    refine Continuous.min ?_ (hd.clm_apply continuous_id)
    unfold dot; fun_prop
  rcases (energySurface H).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h hc.continuousOn
    exact ⟨_, hpos x₀ hx₀, fun x hx => ⟨(hmin hx).trans (min_le_left _ _), (hmin hx).trans (min_le_right _ _)⟩⟩

private theorem exists_path (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ J₁ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (hJ₁ : IsCompatibleXiStructure H J₁) :
    ∃ J : ℝ → V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2) ∧
      (∀ s, IsCompatibleXiStructure H (J s)) ∧
      ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → J 0 x v = J₀ x v ∧ J 1 x v = J₁ x v := by
  obtain ⟨c, hc, hlow⟩ := lower H hH
  obtain ⟨g, hg, hgc⟩ := cut_inv c hc
  obtain ⟨φ, hφ, hφc⟩ := cut_inv_sqrt
  have hW1 := cd_W hH.1 hg cd_q1
  have hW2 := cd_W hH.1 hg cd_q2
  set A : ℝ × V 1 → V 1 →L[ℝ] V 1 := fun q =>
    (1 - Real.smoothTransition q.1) • J₀ q.2 + Real.smoothTransition q.1 • J₁ q.2 with hA
  have hθ : ContDiff ℝ ∞ (fun q : ℝ × V 1 => Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hAs : ContDiff ℝ ∞ A :=
    ((contDiff_const.sub hθ).smul (hJ₀.1.comp contDiff_snd)).add (hθ.smul (hJ₁.1.comp contDiff_snd))
  set D : ℝ × V 1 → ℝ := fun q =>
    g (dot q.2 q.2) * omega0 (A q (W H g q2 q.2)) (A q (W H g q1 q.2)) with hD
  have hDs : ContDiff ℝ ∞ D := by
    refine ContDiff.mul (hg.comp ?_) (cd_om (hAs.clm_apply (hW2.comp contDiff_snd))
      (hAs.clm_apply (hW1.comp contDiff_snd)))
    unfold dot
    exact ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  -- the pointwise description on the level
  have key : ∀ s : ℝ, ∀ x ∈ energySurface H, ∃ (E F : V 1) (a b c' δ : ℝ), IsInXi H x E ∧ IsInXi H x F ∧
      omega0 E F = 1 ∧ (∀ v, IsInXi H x v → ∃ p q : ℝ, v = p • E + q • F) ∧ 0 < b ∧
      a ^ 2 + b * c' = -δ ∧ 1 / 2 ≤ δ ∧ D (s, x) = δ ∧
      A (s, x) E = a • E + b • F ∧ A (s, x) F = c' • E + (-a) • F ∧
      ((Real.smoothTransition s = 0 ∨ Real.smoothTransition s = 1) → δ = 1) := by
    intro s x hx
    obtain ⟨hl1, hl2⟩ := hlow x hx
    have hdd : 0 < dot x x := hc.trans_le hl1
    set E := ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x)) with hE
    set F := ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x)) with hF
    obtain ⟨-, -, hfr⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1
    obtain ⟨hEx, hFx, hEF⟩ := hfr x (hH.2.2 x hx)
    have hsp : ∀ v, IsInXi H x v → ∃ p q : ℝ, v = p • E + q • F := fun v hv =>
      ⟨_, _, eq_xiCoordC_smul_xiFrame H hH hx hv⟩
    obtain ⟨a0, b0, c0, hb0, hd0, h0E, h0F⟩ := mat hJ₀ hx hEx hFx hEF hsp
    obtain ⟨a1, b1, c1, hb1, hd1, h1E, h1F⟩ := mat hJ₁ hx hEx hFx hEF hsp
    set t := Real.smoothTransition s with ht
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg s
    have ht1 : t ≤ 1 := Real.smoothTransition.le_one s
    set a := (1 - t) * a0 + t * a1
    set b := (1 - t) * b0 + t * b1
    set c' := (1 - t) * c0 + t * c1
    have hAE : A (s, x) E = a • E + b • F := by
      have : A (s, x) E = (1 - t) • J₀ x E + t • J₁ x E := rfl
      rw [this, h0E, h1E]; simp only [a, b]; module
    have hAF : A (s, x) F = c' • E + (-a) • F := by
      have : A (s, x) F = (1 - t) • J₀ x F + t • J₁ x F := rfl
      rw [this, h0F, h1F]; simp only [a, c']; module
    have hr : HryniewiczCriterion.euclidNorm (toR4 x) * HryniewiczCriterion.euclidNorm (toR4 x) =
        dot x x := Real.mul_self_sqrt hdd.le
    set r := HryniewiczCriterion.euclidNorm (toR4 x) with hrdef
    have hr0 : r ≠ 0 := by intro h; rw [h] at hr; linarith
    have hW2' : W H g q2 x = r • E := by
      have : E = r⁻¹ • W H g q2 x := by
        simp only [W, hgc _ hl2, ← div_eq_mul_inv]; rfl
      rw [this, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have hW1' : W H g q1 x = r • F := by
      have : F = r⁻¹ • W H g q1 x := by
        simp only [W, hgc _ hl2, ← div_eq_mul_inv]; rfl
      rw [this, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have hc0 : c0 = -(1 + a0 ^ 2) / b0 := by field_simp; linarith
    have hc1 : c1 = -(1 + a1 ^ 2) / b1 := by field_simp; linarith
    have hmix : 0 ≤ -(2 * a0 * a1 + b0 * c1 + b1 * c0) := by
      have : -(2 * a0 * a1 + b0 * c1 + b1 * c0) =
          ((a0 * b1 - a1 * b0) ^ 2 + b0 ^ 2 + b1 ^ 2) / (b0 * b1) := by
        rw [hc0, hc1]; field_simp; ring
      rw [this]; positivity
    have hδ : a ^ 2 + b * c' =
        -((1 - t) ^ 2 + t ^ 2 + t * (1 - t) * -(2 * a0 * a1 + b0 * c1 + b1 * c0)) := by
      simp only [a, b, c']
      linear_combination (1 - t) ^ 2 * hd0 + t ^ 2 * hd1
    refine ⟨E, F, a, b, c', _, hEx, hFx, hEF, hsp, ?_, hδ, ?_, ?_, hAE, hAF, ?_⟩
    · simp only [b]
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h]; linarith
      · have := mul_nonneg (sub_nonneg.2 ht1) hb0.le
        have := mul_pos h hb1
        linarith
    · have := mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) hmix
      nlinarith [sq_nonneg (2 * t - 1)]
    · have e := om_lin E F hEF a b c' (-a)
      have e' : omega0 (A (s, x) (r • E)) (A (s, x) (r • F)) = r * r * (a * -a - b * c') := by
        rw [← e, map_smul, map_smul, hAE, hAF]
        simp only [om, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have : D (s, x) = g (dot x x) * omega0 (A (s, x) (r • E)) (A (s, x) (r • F)) := by
        simp only [hD, hW1', hW2']
      rw [this, e', hgc _ hl1, hr]
      field_simp
      linarith
    · rintro (h | h) <;> rw [h] <;> ring
  refine ⟨fun s x => φ (D (s, x)) • A (s, x), (hφ.comp hDs).smul hAs, fun s => ⟨?_, ?_⟩, ?_⟩
  · exact ((hφ.comp hDs).smul hAs).comp (contDiff_const.prodMk contDiff_id)
  · intro x hx v w hv hw
    obtain ⟨E, F, a, b, c', δ, hE, hF, hEF, hsp, hb, hdet, hδ, hDδ, hAE, hAF, -⟩ := key s x hx
    obtain ⟨p, q, rfl⟩ := hsp v hv
    obtain ⟨p', q', rfl⟩ := hsp w hw
    have hδ0 : 0 < δ := by linarith
    have hφδ : φ (D (s, x)) = (√δ)⁻¹ := by rw [hDδ, hφc _ hδ]
    set k := (√δ)⁻¹ with hk
    have hk2 : k ^ 2 * δ = 1 := by
      rw [hk, inv_pow, Real.sq_sqrt hδ0.le, inv_mul_cancel₀ hδ0.ne']
    have hk0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hδ0)
    have hJv : ∀ p q : ℝ, (φ (D (s, x)) • A (s, x)) (p • E + q • F) =
        (k * (p * a + q * c')) • E + (k * (p * b - q * a)) • F := by
      intro p q
      rw [hφδ, ContinuousLinearMap.smul_apply, map_add, map_smul, map_smul, hAE, hAF]
      module
    have hin : ∀ p q : ℝ, IsInXi H x (p • E + q • F) := by
      intro p q
      refine ⟨?_, by rw [map_add, map_smul, map_smul, hE.2, hF.2]; simp⟩
      have h1 := hE.1; have h2 := hF.1
      simp only [liouville, om, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linear_combination p * h1 + q * h2
    refine ⟨by rw [hJv]; exact hin _ _, ?_, ?_, ?_⟩
    · rw [hJv, hJv]
      have e1 : k * (k * (p * a + q * c') * a + k * (p * b - q * a) * c') = -p := by
        linear_combination k ^ 2 * p * hdet - p * hk2
      have e2 : k * (k * (p * a + q * c') * b - k * (p * b - q * a) * a) = -q := by
        linear_combination k ^ 2 * q * hdet - q * hk2
      rw [e1, e2]; module
    · intro hne
      rw [hJv, om_lin E F hEF]
      have hpq : p ≠ 0 ∨ q ≠ 0 := by
        by_contra h; push_neg at h; exact hne (by rw [h.1, h.2]; simp)
      have hid : b * (p * (k * (p * b - q * a)) - q * (k * (p * a + q * c'))) =
          k * ((p * b - q * a) ^ 2 + q ^ 2 * δ) := by
        linear_combination -k * q ^ 2 * hdet
      have hpos : 0 < (p * b - q * a) ^ 2 + q ^ 2 * δ := by
        by_cases hq : q = 0
        · have hp : p ≠ 0 := by rcases hpq with h | h; exacts [h, absurd hq h]
          subst hq
          have : p * b ≠ 0 := mul_ne_zero hp hb.ne'
          have := sq_pos_of_ne_zero this
          simpa using this
        · have := mul_pos (sq_pos_of_ne_zero hq) hδ0
          nlinarith [sq_nonneg (p * b - q * a)]
      have := mul_pos hk0 hpos
      rw [← hid] at this
      exact (mul_pos_iff_of_pos_left hb).1 this
    · rw [hJv, hJv, om_lin E F hEF, om_lin E F hEF]
      linear_combination -(k ^ 2 * (p * q' - q * p')) * hdet + (p * q' - q * p') * hk2
  · intro x hx v hv
    constructor
    · obtain ⟨E, F, a, b, c', δ, -, -, -, -, -, -, hδ, hDδ, -, -, h1⟩ := key 0 x hx
      have hz : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
      rw [h1 (Or.inl hz)] at hDδ
      simp only [ContinuousLinearMap.smul_apply, hDδ]
      rw [hφc 1 (by norm_num)]
      simp [hA, hz]
    · obtain ⟨E, F, a, b, c', δ, -, -, -, -, -, -, hδ, hDδ, -, -, h1⟩ := key 1 x hx
      have hz : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
      rw [h1 (Or.inr hz)] at hDδ
      simp only [ContinuousLinearMap.smul_apply, hDδ]
      rw [hφc 1 (by norm_num)]
      simp [hA, hz]

end CJP

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ J₁ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (hJ₁ : IsCompatibleXiStructure H J₁) :
    ∃ J : ℝ → V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2) ∧
      (∀ s, IsCompatibleXiStructure H (J s)) ∧
      ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → J 0 x v = J₀ x v ∧ J 1 x v = J₁ x v :=
  CJP.exists_path H hH J₀ J₁ hJ₀ hJ₁

end

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Any two compatible complex structures on `ξ` over a strictly star-shaped level are joined by a jointly smooth
one-parameter family of compatible structures. The endpoints agree with the given structures on `ξ` over the level. -/
theorem exists_contDiff_family_isCompatibleXiStructure (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ J₁ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (hJ₁ : IsCompatibleXiStructure H J₁) :
    ∃ J : ℝ → V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2) ∧
      (∀ s, IsCompatibleXiStructure H (J s)) ∧
      ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → J 0 x v = J₀ x v ∧ J 1 x v = J₁ x v := by
  first
  | exact _root_.solution H hH J₀ J₁ hJ₀ hJ₁
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
