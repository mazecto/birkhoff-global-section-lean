import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

section


open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- complex coordinate of `M v` -/
private theorem ba_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    M.mulVec (rotationVector s) =
      ![M 0 0 * Real.cos s + M 0 1 * Real.sin s, M 1 0 * Real.cos s + M 1 1 * Real.sin s] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotationVector]

private theorem ba_polar {a b s θ : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : a = M 0 0 * Real.cos s + M 0 1 * Real.sin s)
    (hb : b = M 1 0 * Real.cos s + M 1 1 * Real.sin s) (r : ℝ) :
    M.mulVec (rotationVector s) = r • rotationVector θ ↔
      (Complex.mk a b) = r * Complex.exp (θ * Complex.I) := by
  rw [ba_mulVec, ← ha, ← hb, Complex.ext_iff, funext_iff, Fin.forall_fin_two]
  simp [rotationVector, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem exists_isAngleLift_near_aux (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContinuousOn (fun t i j => φ t i j) (Icc 0 1))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContinuousOn (fun t i j => ψ t i j) (Icc 0 1) → ψ 0 = φ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) →
      ∀ (s : ℝ) (η : ℝ → ℝ), IsAngleLift ψ s η →
        ∃ θ : ℝ → ℝ, IsAngleLift φ s θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |θ t - η t| < δ := by
  have hφe : ∀ i j, ContinuousOn (fun t => φ t i j) (Icc 0 1) := fun i j =>
    continuousOn_pi.1 (continuousOn_pi.1 hφ i) j
  -- lower bound
  obtain ⟨m, hm, hmb⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
      m ≤ ‖Complex.mk (φ t 0 0 * Real.cos s + φ t 0 1 * Real.sin s)
        (φ t 1 0 * Real.cos s + φ t 1 1 * Real.sin s)‖ := by
    set F : ℝ × ℂ → ℂ := fun q => Complex.mk (φ q.1 0 0 * q.2.re + φ q.1 0 1 * q.2.im)
      (φ q.1 1 0 * q.2.re + φ q.1 1 1 * q.2.im) with hF
    have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) := by
      have e : F = fun q => ((φ q.1 0 0 * q.2.re + φ q.1 0 1 * q.2.im : ℝ) : ℂ) +
          ((φ q.1 1 0 * q.2.re + φ q.1 1 1 * q.2.im : ℝ) : ℂ) * Complex.I := by
        funext q; exact Complex.mk_eq_add_mul_I _ _
      have hc : ∀ i j, ContinuousOn (fun q : ℝ × ℂ => φ q.1 i j)
          (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) := fun i j =>
        (hφe i j).comp continuousOn_fst fun q hq => hq.1
      have hr : ContinuousOn (fun q : ℝ × ℂ => q.2.re) (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) :=
        (Complex.continuous_re.comp continuous_snd).continuousOn
      have hi : ContinuousOn (fun q : ℝ × ℂ => q.2.im) (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) :=
        (Complex.continuous_im.comp continuous_snd).continuousOn
      rw [e]
      exact (Complex.continuous_ofReal.comp_continuousOn
          (((hc 0 0).mul hr).add ((hc 0 1).mul hi))).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (((hc 1 0).mul hr).add ((hc 1 1).mul hi))).mul continuousOn_const)
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) :=
      isCompact_Icc.prod (isCompact_sphere _ _)
    have hne : (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1).Nonempty :=
      ⟨(0, 1), by simp⟩
    obtain ⟨q, hq, hqm⟩ := hK.exists_isMinOn hne hFc.norm
    refine ⟨‖F q‖, ?_, fun t ht s => ?_⟩
    · rw [norm_pos_iff]
      intro h0
      have h1 : φ q.1 0 0 * q.2.re + φ q.1 0 1 * q.2.im = 0 := congrArg Complex.re h0
      have h2 : φ q.1 1 0 * q.2.re + φ q.1 1 1 * q.2.im = 0 := congrArg Complex.im h0
      have hd := hdet q.1 hq.1
      rw [Matrix.det_fin_two] at hd
      have hre : q.2.re = 0 := by
        have : (φ q.1 0 0 * φ q.1 1 1 - φ q.1 0 1 * φ q.1 1 0) * q.2.re = 0 := by
          linear_combination φ q.1 1 1 * h1 - φ q.1 0 1 * h2
        exact (mul_eq_zero.1 this).resolve_left hd
      have him : q.2.im = 0 := by
        have : (φ q.1 0 0 * φ q.1 1 1 - φ q.1 0 1 * φ q.1 1 0) * q.2.im = 0 := by
          linear_combination φ q.1 0 0 * h2 - φ q.1 1 0 * h1
        exact (mul_eq_zero.1 this).resolve_left hd
      have h3 : q.2 = 0 := Complex.ext hre him
      have h4 := hq.2
      rw [h3] at h4
      simp at h4
    · have h := hqm (a := (t, Complex.exp (s * Complex.I)))
        ⟨ht, by simp [Complex.norm_exp_ofReal_mul_I]⟩
      simpa [hF, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h
  -- smallness for the argument
  have hargc : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg (by simp)
  obtain ⟨ρ, hρ, hρa⟩ := Metric.continuousAt_iff.1 hargc δ hδ
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hsl : ∀ z : ℂ, ‖z - 1‖ < ρ' → z ∈ Complex.slitPlane ∧ |Complex.arg z| < δ := by
    intro z hz
    constructor
    · left
      have h1 := (Complex.abs_re_le_norm (z - 1)).trans_lt (hz.trans_le (min_le_right _ _))
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
      linarith [h1.1]
    · have := hρa (x := z) (by rw [dist_eq_norm]; exact hz.trans_le (min_le_left _ _))
      simpa [Real.dist_eq] using this
  refine ⟨m * ρ' / 16, by positivity, ?_⟩
  intro ψ hψ hψ0 hclose s η hη
  have hψe : ∀ i j, ContinuousOn (fun t => ψ t i j) (Icc 0 1) := fun i j =>
    continuousOn_pi.1 (continuousOn_pi.1 hψ i) j
  set A : ℝ → ℂ := fun t => Complex.mk (φ t 0 0 * Real.cos s + φ t 0 1 * Real.sin s)
        (φ t 1 0 * Real.cos s + φ t 1 1 * Real.sin s) with hA
  set B : ℝ → ℂ := fun t => Complex.mk (ψ t 0 0 * Real.cos s + ψ t 0 1 * Real.sin s)
        (ψ t 1 0 * Real.cos s + ψ t 1 1 * Real.sin s) with hB
  have hcont : ∀ χ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, ContinuousOn (fun t => χ t i j) (Icc 0 1)) →
      ContinuousOn (fun t => Complex.mk (χ t 0 0 * Real.cos s + χ t 0 1 * Real.sin s)
        (χ t 1 0 * Real.cos s + χ t 1 1 * Real.sin s)) (Icc 0 1) := by
    intro χ hχ
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp_continuousOn
          (((hχ 0 0).mul continuousOn_const).add ((hχ 0 1).mul continuousOn_const))).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (((hχ 1 0).mul continuousOn_const).add ((hχ 1 1).mul continuousOn_const))).mul
          continuousOn_const)
  have hAc : ContinuousOn A (Icc 0 1) := hcont φ hφe
  have hBc : ContinuousOn B (Icc 0 1) := hcont ψ hψe
  have hBA : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t - B t‖ ≤ m * ρ' / 4 := by
    intro t ht
    have hcs := Real.abs_cos_le_one s
    have hss := Real.abs_sin_le_one s
    have hent : ∀ i, |(φ t i 0 * Real.cos s + φ t i 1 * Real.sin s) -
        (ψ t i 0 * Real.cos s + ψ t i 1 * Real.sin s)| ≤ m * ρ' / 8 := by
      intro i
      have e : (φ t i 0 * Real.cos s + φ t i 1 * Real.sin s) -
        (ψ t i 0 * Real.cos s + ψ t i 1 * Real.sin s) =
        -((ψ t i 0 - φ t i 0) * Real.cos s) - (ψ t i 1 - φ t i 1) * Real.sin s := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul]
      have h1 := mul_le_mul (hclose t ht i 0).le hcs (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hclose t ht i 1).le hss (abs_nonneg _) (by positivity)
      linarith
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h0 := hent 0
    have h1 := hent 1
    simp only [hA, hB, Complex.sub_re, Complex.sub_im]
    linarith
  have hBm : ∀ t ∈ Icc (0 : ℝ) 1, m / 2 ≤ ‖B t‖ := by
    intro t ht
    have h1 := hmb t ht s
    have h2 := norm_sub_norm_le (A t) (B t)
    have h3 := hBA t ht
    have h4 : m * ρ' ≤ m := mul_le_of_le_one_right hm.le (min_le_right _ _)
    simp only [hA] at h2 h3 ⊢
    linarith
  have hB0 : ∀ t ∈ Icc (0 : ℝ) 1, B t ≠ 0 := fun t ht h => by
    have := hBm t ht
    rw [h, norm_zero] at this
    linarith
  have hA0 : ∀ t ∈ Icc (0 : ℝ) 1, A t ≠ 0 := fun t ht h => by
    have := hmb t ht s
    change m ≤ ‖A t‖ at this
    rw [h, norm_zero] at this
    linarith
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t / B t - 1‖ < ρ' := by
    intro t ht
    have e : A t / B t - 1 = (A t - B t) / B t := by
      have := hB0 t ht
      field_simp
    rw [e, norm_div, div_lt_iff₀ (norm_pos_iff.2 (hB0 t ht))]
    have := mul_le_mul_of_nonneg_left (hBm t ht) hρ'0.le
    have h5 : 0 < ρ' * m := by positivity
    linarith [hBA t ht]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdiv : ContinuousOn (fun t => A t / B t) (Icc 0 1) := hAc.div hBc hB0
  refine ⟨fun t => η t + Complex.arg (A t / B t), ⟨?_, ?_, ?_⟩, fun t ht => ?_⟩
  · refine hη.1.add fun t ht => ?_
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun t => A t / B t)
      (Complex.continuousAt_arg (hsl _ (hq t ht)).1) (hdiv t ht)
  · have hAB : A 0 = B 0 := by simp only [hA, hB, hψ0]
    have h1 : A 0 / B 0 = 1 := by rw [hAB]; exact div_self (hB0 0 h01)
    simp only [h1, Complex.arg_one, add_zero]
    exact hη.2.1
  · intro t ht
    obtain ⟨r, hr, hr'⟩ := hη.2.2 t ht
    have h1 : B t = r * Complex.exp (η t * Complex.I) := (ba_polar rfl rfl r).1 hr'
    refine ⟨‖A t / B t‖ * r,
      mul_pos (norm_pos_iff.2 (div_ne_zero (hA0 t ht) (hB0 t ht))) hr, ?_⟩
    refine (ba_polar rfl rfl _).2 ?_
    change A t = _
    have h2 := Complex.norm_mul_exp_arg_mul_I (A t / B t)
    calc A t = (A t / B t) * B t := (div_mul_cancel₀ _ (hB0 t ht)).symm
      _ = (‖A t / B t‖ * Complex.exp (Complex.arg (A t / B t) * Complex.I)) *
          (r * Complex.exp (η t * Complex.I)) := by rw [h2, ← h1]
      _ = _ := by
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
  · simpa using (hsl _ (hq t ht)).2

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContinuousOn (fun t i j => φ t i j) (Icc 0 1))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContinuousOn (fun t i j => ψ t i j) (Icc 0 1) → ψ 0 = φ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) →
      ∀ (s : ℝ) (η : ℝ → ℝ), IsAngleLift ψ s η →
        ∃ θ : ℝ → ℝ, IsAngleLift φ s θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |θ t - η t| < δ :=
  exists_isAngleLift_near_aux φ hφ hdet δ hδ

end

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- Stability of angle lifts: if `ψ` is uniformly close on `[0, 1]` to a path `φ` of invertible matrices and
`ψ 0 = φ 0`, then every angle lift of `ψ` is uniformly close to an angle lift of `φ` with the same start. -/
theorem exists_isAngleLift_near (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContinuousOn (fun t i j => φ t i j) (Icc 0 1))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContinuousOn (fun t i j => ψ t i j) (Icc 0 1) → ψ 0 = φ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) →
      ∀ (s : ℝ) (η : ℝ → ℝ), IsAngleLift ψ s η →
        ∃ θ : ℝ → ℝ, IsAngleLift φ s θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |θ t - η t| < δ := by
  first
  | exact _root_.solution φ hφ hdet δ hδ
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
