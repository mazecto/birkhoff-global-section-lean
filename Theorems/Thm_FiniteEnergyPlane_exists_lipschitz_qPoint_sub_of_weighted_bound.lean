import Definitions.Def_FiniteEnergyPlane_QMember
import Mathlib
import Theorems.Thm_CauchyRiemannIndex_exists_continuous_representative_of_mem_W1p
import Theorems.Thm_FiniteEnergyPlane_memLp_four_of_exp_bound

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

namespace CJP2

private lemma eq_right {χ : ℝ → ℝ} {a b : ℝ} (h : IsSlopeWeight χ a b) {s : ℝ}
    (hs : 1 ≤ s) : χ s = χ 1 + b * (s - 1) := by
  rcases hs.eq_or_lt with rfl | hs
  · ring
  have hd : Differentiable ℝ χ := h.1.differentiable (by simp)
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope χ hs hd.continuous.continuousOn
    hd.differentiableOn
  have hb : deriv χ c = b := h.2.2 c hc.1.le
  rw [hb, eq_div_iff (by linarith)] at hc'
  linarith

private lemma eq_left {χ : ℝ → ℝ} {a b : ℝ} (h : IsSlopeWeight χ a b) {s : ℝ}
    (hs : s ≤ -1) : χ s = χ (-1) + a * (s + 1) := by
  rcases hs.eq_or_lt with rfl | hs
  · ring
  have hd : Differentiable ℝ χ := h.1.differentiable (by simp)
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope χ hs hd.continuous.continuousOn
    hd.differentiableOn
  have ha : deriv χ c = a := h.2.1 c hc.2.le
  rw [ha, eq_div_iff (by linarith)] at hc'
  linarith

private lemma bdd_mid (g : ℝ → ℝ) (hg : Continuous g) (D : ℝ) (h : ∀ s, (s ≤ -1 ∨ 1 ≤ s) → |g s| ≤ D) :
    ∃ M, 0 ≤ M ∧ ∀ s, |g s| ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max (max B D) 0, le_max_right _ _, fun s => ?_⟩
  rcases le_or_gt s (-1) with h1 | h1
  · exact (h s (Or.inl h1)).trans ((le_max_right _ _).trans (le_max_left _ _))
  rcases le_or_gt 1 s with h2 | h2
  · exact (h s (Or.inr h2)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hB s ⟨h1.le, h2.le⟩).trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma slope_bd {χ : ℝ → ℝ} {a b : ℝ} (h : IsSlopeWeight χ a b) :
    ∃ M, 0 ≤ M ∧ ∀ s, |χ s - (a * min s 0 + b * max s 0)| ≤ M := by
  refine bdd_mid _ (h.1.continuous.sub ((continuous_const.mul (continuous_id.min continuous_const)).add
    (continuous_const.mul (continuous_id.max continuous_const)))) (max |χ (-1) + a| |χ 1 - b|) fun s hs => ?_
  rcases hs with hs | hs
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), eq_left h hs]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    congr 1; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), eq_right h hs]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    congr 1; ring

private lemma beta_bdd {β : ℝ → ℝ} (hβ : IsLeftCutoff β) : ∃ M, 0 ≤ M ∧ ∀ s, |β s| ≤ M := by
  refine bdd_mid _ hβ.1.continuous 1 fun s hs => ?_
  rcases hs with hs | hs
  · rw [hβ.2.1 s hs]; simp
  · rw [hβ.2.2 s (by linarith)]; simp

/-- The elementary weight inequalities; `R = 1 + e^{2πs}`. -/
private lemma weights (lam δ δT : ℝ) (hlam : lam < δ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧ ∀ s : ℝ,
      let R := 1 + Real.exp (2 * π * s)
      let h := Real.exp (-(κ * |s|))
      Real.exp (χT s) ≤ K * R ∧
      Real.exp (-χT s) * R ≤ K * Real.exp (-χN s) ∧
      Real.exp (-χN s) * R ^ (lam / (2 * π)) * Real.exp (χT s) ≤ K * R ∧
      Real.exp (-χN s) * R ^ (lam / (2 * π)) * Real.exp (2 * π * s) ≤ K * h * R ∧
      Real.exp (-χN s) * |β s| * Real.exp (2 * π * s) ≤ K * h * R ∧
      Real.exp (-χN s) * |β s| * Real.exp (χT s) ≤ K * R ∧
      Real.exp (χN s) ≤ K ∧ |β s| ≤ K := by
  obtain ⟨M₁, hM₁, h₁⟩ := slope_bd hχT
  obtain ⟨M₂, hM₂, h₂⟩ := slope_bd hχN
  obtain ⟨B, hB, hb⟩ := beta_bdd hβ
  have hpi := Real.pi_pos
  have hd : δ < δT := (le_max_left _ _).trans_lt hδT.1
  set M := M₁ + M₂ with hM
  set K := 2 * Real.exp (2 * M) * (1 + B) with hK
  have hE : 1 ≤ Real.exp (2 * M) := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hKE : 2 * Real.exp (2 * M) ≤ K := by rw [hK]; nlinarith
  have hKB : Real.exp (2 * M) * B ≤ K := by rw [hK]; nlinarith
  refine ⟨K, min π (δ - lam), hK1, lt_min hpi (by linarith), fun s => ?_⟩
  intro R h
  set m := min s 0 with hm
  set p := max s 0 with hp
  have hm0 : m ≤ 0 := min_le_right _ _
  have hp0 : 0 ≤ p := le_max_right _ _
  have hs : s = m + p := by rw [hm, hp, min_add_max, add_zero]
  have habs : |s| = p - m := by
    rcases le_total s 0 with h | h
    · rw [abs_of_nonpos h, hm, hp, min_eq_left h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, hm, hp, min_eq_right h, max_eq_left h]; ring
  have hκ1 : min π (δ - lam) * |s| ≤ -(π * m) + (δ - lam) * p := by
    rw [habs]
    nlinarith [min_le_left π (δ - lam), min_le_right π (δ - lam)]
  have a1 : -M₁ ≤ χT s - (π * m + (2 * π + δT) * p) ∧ χT s - (π * m + (2 * π + δT) * p) ≤ M₁ := abs_le.1 (h₁ s)
  have a2 : -M₂ ≤ χN s - (π * m + δ * p) ∧ χN s - (π * m + δ * p) ≤ M₂ := abs_le.1 (h₂ s)
  have hR1 : Real.exp (2 * π * p) ≤ R := by
    rcases le_total s 0 with h | h
    · rw [hp, max_eq_right h, mul_zero, Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [hp, max_eq_left h]; exact le_add_of_nonneg_left zero_le_one
  have hR2 : R ≤ 2 * Real.exp (2 * π * p) := by
    have e1 : 1 ≤ Real.exp (2 * π * p) := Real.one_le_exp (by positivity)
    have e2 : Real.exp (2 * π * s) ≤ Real.exp (2 * π * p) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    show 1 + _ ≤ _
    linarith
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR1
  have hRl : R ^ (lam / (2 * π)) ≤ Real.exp (lam * p) := by
    have e1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hR1
      (div_nonpos_of_nonpos_of_nonneg (by linarith : lam ≤ 0) (by positivity : 0 ≤ 2 * π))
    refine e1.trans (le_of_eq ?_)
    rw [← Real.exp_mul]; congr 1; field_simp
  have hRl0 : 0 ≤ R ^ (lam / (2 * π)) := (Real.rpow_pos_of_pos hR0 _).le
  have up : ∀ E : ℝ, E ≤ 2 * M → Real.exp E ≤ K := fun E hE' =>
    (Real.exp_le_exp.2 hE').trans (by linarith [Real.exp_pos (2 * M)])
  have b0 : p * (β s) = 0 := by
    rcases le_total s 0 with h | h
    · rw [hp, max_eq_right h, zero_mul]
    · rw [hβ.2.2 s h, mul_zero]
  have hdp : 0 ≤ (δT - δ) * p := by have := sub_pos.2 hd; positivity
  have hlp : 0 ≤ (δ - lam) * p := by have := sub_pos.2 hlam; positivity
  have hTp : δT * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδT.2.le hp0
  have hδp : δ * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ.le hp0
  have hpm : π * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpi.le hm0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc Real.exp (χT s) ≤ Real.exp (2 * M + 2 * π * p) := Real.exp_le_exp.2 (by linarith [a1.2])
      _ = Real.exp (2 * M) * Real.exp (2 * π * p) := Real.exp_add _ _
      _ ≤ K * R := mul_le_mul (up _ le_rfl) hR1 (Real.exp_pos _).le (by linarith)
  · calc Real.exp (-χT s) * R ≤ Real.exp (-χT s) * (2 * Real.exp (2 * π * p)) := by gcongr
      _ = 2 * Real.exp (-χT s + 2 * π * p) := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (2 * M + -χN s) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [a1.1, a2.2])) (by norm_num)
      _ = 2 * Real.exp (2 * M) * Real.exp (-χN s) := by rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (-χN s) := by gcongr
  · calc Real.exp (-χN s) * R ^ (lam / (2 * π)) * Real.exp (χT s)
        ≤ Real.exp (-χN s) * Real.exp (lam * p) * Real.exp (χT s) := by gcongr
      _ = Real.exp (-χN s + lam * p + χT s) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (2 * M + 2 * π * p) := Real.exp_le_exp.2 (by linarith [a1.2, a2.1])
      _ = Real.exp (2 * M) * Real.exp (2 * π * p) := Real.exp_add _ _
      _ ≤ K * R := mul_le_mul (up _ le_rfl) hR1 (Real.exp_pos _).le (by linarith)
  · calc Real.exp (-χN s) * R ^ (lam / (2 * π)) * Real.exp (2 * π * s)
        ≤ Real.exp (-χN s) * Real.exp (lam * p) * Real.exp (2 * π * s) := by gcongr
      _ = Real.exp (-χN s + lam * p + 2 * π * s) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (2 * M + -(min π (δ - lam) * |s|) + 2 * π * p) := by
          apply Real.exp_le_exp.2
          have : 2 * π * s = 2 * (π * m) + 2 * π * p := by rw [hs]; ring
          linarith [a2.1]
      _ = Real.exp (2 * M) * h * Real.exp (2 * π * p) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ K * h * R := by
          have := Real.exp_pos (-(min π (δ - lam) * |s|))
          have h1 := up _ (le_refl (2 * M))
          gcongr
  · by_cases hβ0 : β s = 0
    · rw [hβ0, abs_zero, mul_zero, zero_mul]
      have := Real.exp_pos (-(min π (δ - lam) * |s|))
      positivity
    have hp00 : p = 0 := (mul_eq_zero.1 b0).resolve_right hβ0
    calc Real.exp (-χN s) * |β s| * Real.exp (2 * π * s)
        ≤ Real.exp (-χN s) * B * Real.exp (2 * π * s) := by gcongr; exact hb s
      _ = Real.exp (-χN s + 2 * π * s) * B := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (2 * M + -(min π (δ - lam) * |s|)) * B := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB
          rw [hp00] at a2 hκ1 hs
          have : 2 * π * s = 2 * (π * m) := by rw [hs]; ring
          linarith [a2.1]
      _ = Real.exp (2 * M) * B * h := by rw [Real.exp_add]; ring
      _ ≤ K * h := by gcongr
      _ ≤ K * h * R := le_mul_of_one_le_right (by have := Real.exp_pos (-(min π (δ - lam) * |s|)); positivity)
          (le_add_of_nonneg_right (Real.exp_pos _).le)
  · by_cases hβ0 : β s = 0
    · rw [hβ0, abs_zero, mul_zero, zero_mul]; positivity
    have hp00 : p = 0 := (mul_eq_zero.1 b0).resolve_right hβ0
    calc Real.exp (-χN s) * |β s| * Real.exp (χT s)
        ≤ Real.exp (-χN s) * B * Real.exp (χT s) := by gcongr; exact hb s
      _ = Real.exp (-χN s + χT s) * B := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (2 * M) * B := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB
          rw [hp00] at a1 a2
          linarith [a1.2, a2.1]
      _ ≤ K := hKB
      _ ≤ K * R := le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact up _ (by linarith [a2.2])
  · refine (hb s).trans ?_
    rw [hK]; nlinarith

/-- Bound of the perturbation applied to one vector. -/
private lemma realA {K R Z e Rl eT eN B h : ℝ} (hK : 1 ≤ K) (hR : 0 < R) (hZ : 0 ≤ Z) (hZR : Z ≤ R) (he : 0 < e) (hRl : 0 ≤ Rl)
    (heT : 0 < eT) (heN : 0 < eN) (hB : 0 ≤ B) (hh : 0 ≤ h) (hee : e * eN = 1)
    (w1 : eT ≤ K * R) (w3 : e * Rl * eT ≤ K * R) (w4 : e * Rl * Z ≤ K * h * R) (w5 : e * B * Z ≤ K * h * R)
    (w6 : e * B * eT ≤ K * R)
    {A γ β1 α bb c₂ r rl V a b : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β1) (hβ1 : β1 ≤ 1)
    (hα : 0 ≤ α) (hc₂ : 1 ≤ c₂) (hr : R / 2 ≤ r) (hrl0 : 0 ≤ rl) (hrl : rl ≤ c₂ * Rl)
    (hV0 : 0 ≤ V) (hV : V ≤ 2 * (B * γ + eN * β1)) (ha0 : 0 ≤ a) (ha : a ≤ A * Z + eT * α) (hb : b ≤ eN * bb) :
    e * ((rl + V) * (a / r) + b) ≤ 10 * c₂ * K * (A * (h + β1) + α + bb) + (e * eN) * 0 ∨
      bb < 0 := by
  by_cases hbb : bb < 0
  · exact Or.inr hbb
  left
  push_neg at hbb
  have hr0 : 0 < r := by linarith
  have h1 : a / r ≤ 2 * (A * Z + eT * α) / R := by
    rw [div_le_div_iff₀ hr0 hR]
    have : 0 ≤ A * Z + eT * α := by positivity
    nlinarith
  have h2 : e * ((rl + V) * (a / r)) ≤ e * ((c₂ * Rl + 2 * (B * γ + eN * β1)) * (2 * (A * Z + eT * α) / R)) := by
    have : 0 ≤ a / r := by positivity
    gcongr
  have h3 : e * ((c₂ * Rl + 2 * (B * γ + eN * β1)) * (2 * (A * Z + eT * α) / R)) =
      (2 * c₂ * A * (e * Rl * Z) + 2 * c₂ * α * (e * Rl * eT) + 4 * γ * A * (e * B * Z) + 4 * γ * α * (e * B * eT)
        + 4 * (e * eN) * β1 * A * Z + 4 * (e * eN) * β1 * α * eT) / R := by
    field_simp; ring
  have h4 : (2 * c₂ * A * (e * Rl * Z) + 2 * c₂ * α * (e * Rl * eT) + 4 * γ * A * (e * B * Z) + 4 * γ * α * (e * B * eT)
        + 4 * (e * eN) * β1 * A * Z + 4 * (e * eN) * β1 * α * eT) / R ≤
      2 * c₂ * A * (K * h) + 2 * c₂ * α * K + 4 * A * (K * h) + 4 * α * K + 4 * β1 * A + 4 * α * K := by
    rw [div_le_iff₀ hR, hee]
    have i1 : 2 * c₂ * A * (e * Rl * Z) ≤ 2 * c₂ * A * (K * h * R) := by gcongr
    have i2 : 2 * c₂ * α * (e * Rl * eT) ≤ 2 * c₂ * α * (K * R) := by gcongr
    have i3 : 4 * γ * A * (e * B * Z) ≤ 4 * 1 * A * (K * h * R) := by gcongr
    have i4 : 4 * γ * α * (e * B * eT) ≤ 4 * 1 * α * (K * R) := by gcongr
    have i5 : 4 * 1 * β1 * A * Z ≤ 4 * 1 * β1 * A * R := by gcongr
    have i6 : 4 * 1 * β1 * α * eT ≤ 4 * 1 * 1 * α * (K * R) := by gcongr
    linarith
  have h5 : e * b ≤ bb := by
    calc e * b ≤ e * (eN * bb) := by gcongr
      _ = bb := by rw [← mul_assoc, hee, one_mul]
  have hcK : 1 ≤ c₂ * K := one_le_mul_of_one_le_of_one_le hc₂ hK
  have hKc : K ≤ c₂ * K := le_mul_of_one_le_left (by linarith) hc₂
  have j1 : 4 * A * (K * h) ≤ 4 * A * (c₂ * K * h) := by gcongr
  have j2 : 8 * α * K ≤ 8 * α * (c₂ * K) := by gcongr
  have j3 : 4 * β1 * A ≤ 4 * β1 * A * (c₂ * K) := le_mul_of_one_le_right (by positivity) hcK
  have j4 : bb ≤ bb * (c₂ * K) := le_mul_of_one_le_right hbb hcK
  have j5 : 0 ≤ A * h * (c₂ * K) := by positivity
  have j6 : 0 ≤ A * β1 * (c₂ * K) := by positivity
  have j7 : 0 ≤ bb * (c₂ * K) := by positivity
  rw [mul_add]
  linarith [h2, h3, h4]

set_option maxHeartbeats 2000000 in
/-- Bound of the change of the perturbation between two points. -/
private lemma realB {K R Z e Rl eT eN B h : ℝ} (hK : 1 ≤ K) (hR : 0 < R) (hZ : 0 ≤ Z) (hZR : Z ≤ R) (he : 0 < e) (hRl : 0 ≤ Rl)
    (heT : 0 < eT) (heN : 0 < eN) (hB : 0 ≤ B) (hh : 0 ≤ h) (hee : e * eN = 1) (hBK : B ≤ K) (heNK : eN ≤ K)
    (w1 : eT ≤ K * R) (w3 : e * Rl * eT ≤ K * R) (w5 : e * B * Z ≤ K * h * R)
    (w6 : e * B * eT ≤ K * R)
    {A γ β1 α bb c₂ r rl V a b Δ1 Δb Δγ dz dw : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β1) (hβ1 : β1 ≤ 1)
    (hα : 0 ≤ α) (hbb : 0 ≤ bb) (hc₂ : 1 ≤ c₂) (hr : R / 2 ≤ r) (hrl0 : 0 ≤ rl) (hrl : rl ≤ c₂ * Rl)
    (hV0 : 0 ≤ V) (hV : V ≤ 2 * (B * γ + eN * β1)) (ha0 : 0 ≤ a) (ha : a ≤ A * Z + eT * α)
    (hb0 : 0 ≤ b) (hb : b ≤ eN * bb)
    (hΔ1 : 0 ≤ Δ1) (hΔb : 0 ≤ Δb) (hΔγ : 0 ≤ Δγ) (hdz0 : 0 ≤ dz) (hdz : dz ≤ eT * Δ1) (hdw0 : 0 ≤ dw)
    (hdw : dw ≤ B * Δγ + eN * Δb) :
    e * (((rl + V) * (dz / r) + dw) * (a / r) + (dz / r + dw) * b) ≤
      40 * c₂ * K ^ 2 * (Δ1 * (A + α + bb) + Δγ * (A * h + α + bb) + Δb * (A + α + bb)) := by
  have hr0 : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have h1 : a / r ≤ 2 * (A + K * α) := by
    rw [div_le_iff₀ hr0]
    have : a ≤ (A + K * α) * R := by
      calc a ≤ A * Z + eT * α := ha
        _ ≤ A * R + K * R * α := by gcongr
        _ = _ := by ring
    nlinarith [show 0 ≤ A + K * α by positivity]
  have h1' : 0 ≤ a / r := by positivity
  have h2 : dz / r ≤ 2 * K * Δ1 := by
    rw [div_le_iff₀ hr0]
    calc dz ≤ eT * Δ1 := hdz
      _ ≤ K * R * Δ1 := by gcongr
      _ ≤ 2 * K * Δ1 * r := by nlinarith [show 0 ≤ K * Δ1 by positivity]
  -- first group
  have g1 : e * ((rl + V) * (dz / r)) ≤ 10 * c₂ * K * Δ1 := by
    have hh1 : dz / r ≤ 2 * (eT * Δ1) / R := by
      rw [div_le_div_iff₀ hr0 hR]
      have : 0 ≤ eT * Δ1 := by positivity
      nlinarith
    calc e * ((rl + V) * (dz / r)) ≤ e * ((c₂ * Rl + 2 * (B * γ + eN * β1)) * (2 * (eT * Δ1) / R)) := by
          have : 0 ≤ dz / r := by positivity
          gcongr
      _ = (2 * c₂ * Δ1 * (e * Rl * eT) + 4 * γ * Δ1 * (e * B * eT) + 4 * (e * eN) * β1 * Δ1 * eT) / R := by
          field_simp; ring
      _ ≤ 10 * c₂ * K * Δ1 := by
          rw [div_le_iff₀ hR, hee]
          have i2 : 2 * c₂ * Δ1 * (e * Rl * eT) ≤ 2 * c₂ * Δ1 * (K * R) := by gcongr
          have i4 : 4 * γ * Δ1 * (e * B * eT) ≤ 4 * 1 * Δ1 * (K * R) := by gcongr
          have i6 : 4 * 1 * β1 * Δ1 * eT ≤ 4 * 1 * 1 * Δ1 * (K * R) := by gcongr
          have i7 : 8 * Δ1 * (K * R) ≤ 8 * Δ1 * (K * R) * c₂ := le_mul_of_one_le_right (by positivity) hc₂
          linarith
  have g1' : e * ((rl + V) * (dz / r)) * (a / r) ≤ 10 * c₂ * K * Δ1 * (2 * (A + K * α)) := by gcongr
  -- second group
  have g2 : e * dw * (a / r) ≤ 2 * (Δγ * (A * (K * h) + α * K) + Δb * (A + α * K)) := by
    have hh1 : a / r ≤ 2 * (A * Z + eT * α) / R := by
      rw [div_le_div_iff₀ hr0 hR]
      have : 0 ≤ A * Z + eT * α := by positivity
      nlinarith
    calc e * dw * (a / r) ≤ e * (B * Δγ + eN * Δb) * (2 * (A * Z + eT * α) / R) := by gcongr
      _ = (2 * Δγ * A * (e * B * Z) + 2 * Δγ * α * (e * B * eT) + 2 * (e * eN) * Δb * A * Z +
            2 * (e * eN) * Δb * α * eT) / R := by field_simp; ring
      _ ≤ _ := by
          rw [div_le_iff₀ hR, hee]
          have i1 : 2 * Δγ * A * (e * B * Z) ≤ 2 * Δγ * A * (K * h * R) := by gcongr
          have i2 : 2 * Δγ * α * (e * B * eT) ≤ 2 * Δγ * α * (K * R) := by gcongr
          have i3 : 2 * 1 * Δb * A * Z ≤ 2 * 1 * Δb * A * R := by gcongr
          have i4 : 2 * 1 * Δb * α * eT ≤ 2 * 1 * Δb * α * (K * R) := by gcongr
          linarith
  -- third group
  have g3 : (dz / r + dw) * (e * b) ≤ (2 * K * Δ1 + (K * Δγ + K * Δb)) * bb := by
    have i1 : e * b ≤ bb := by
      calc e * b ≤ e * (eN * bb) := by gcongr
        _ = bb := by rw [← mul_assoc, hee, one_mul]
    have i2 : dw ≤ K * Δγ + K * Δb := hdw.trans (by gcongr)
    have : 0 ≤ dz / r := by positivity
    gcongr
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hc0 : 0 < c₂ := by linarith
  have hs : ∀ x, 0 ≤ x → K * x ≤ c₂ * K ^ 2 * x := fun x hx => by
    have : K ≤ c₂ * K ^ 2 := hKK.trans (le_mul_of_one_le_left (by positivity) hc₂)
    gcongr
  have hs1 : ∀ x, 0 ≤ x → x ≤ c₂ * K ^ 2 * x := fun x hx =>
    (le_mul_of_one_le_left hx hK).trans (hs x hx)
  have hs2 : c₂ * K * (Δ1 * A) ≤ c₂ * K ^ 2 * (Δ1 * A) := by gcongr
  have k1 := hs (Δγ * (A * h)) (by positivity)
  have k2 := hs (Δγ * α) (by positivity)
  have k3 := hs1 (Δb * A) (by positivity)
  have k4 := hs (Δb * α) (by positivity)
  have k5 := hs (Δ1 * bb) (by positivity)
  have k6 := hs (Δγ * bb) (by positivity)
  have k7 := hs (Δb * bb) (by positivity)
  have p1 : 0 ≤ c₂ * K ^ 2 * (Δ1 * A) := by positivity
  have p2 : 0 ≤ c₂ * K ^ 2 * (Δ1 * α) := by positivity
  have p3 : 0 ≤ c₂ * K ^ 2 * (Δγ * (A * h)) := by positivity
  have p4 : 0 ≤ c₂ * K ^ 2 * (Δγ * α) := by positivity
  have p5 : 0 ≤ c₂ * K ^ 2 * (Δb * A) := by positivity
  have p6 : 0 ≤ c₂ * K ^ 2 * (Δb * α) := by positivity
  have p7 : 0 ≤ c₂ * K ^ 2 * (Δ1 * bb) := by positivity
  have p8 : 0 ≤ c₂ * K ^ 2 * (Δγ * bb) := by positivity
  have p9 : 0 ≤ c₂ * K ^ 2 * (Δb * bb) := by positivity
  calc e * (((rl + V) * (dz / r) + dw) * (a / r) + (dz / r + dw) * b)
      = e * ((rl + V) * (dz / r)) * (a / r) + e * dw * (a / r) + (dz / r + dw) * (e * b) := by ring
    _ ≤ 10 * c₂ * K * Δ1 * (2 * (A + K * α)) + 2 * (Δγ * (A * (K * h) + α * K) + Δb * (A + α * K)) +
          (2 * K * Δ1 + (K * Δγ + K * Δb)) * bb := by linarith
    _ ≤ _ := by linarith

end CJP2

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

namespace CJP2

/-- The base point. -/
private noncomputable def bp (χT χN β : ℝ → ℝ) (q : ℝ × ℝ) (c a1 b1 : ℂ) : ℂ × ℂ :=
  (cylInf q.1 q.2 + (Real.exp (χT q.1) : ℂ) * a1, (β q.1 : ℂ) * c + (Real.exp (χN q.1) : ℂ) * b1)

/-- The weighted value. -/
private noncomputable def wt (χT χN : ℝ → ℝ) (s : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.exp (-χT s) : ℂ) * u.1, (Real.exp (-χN s) : ℂ) * u.2)

private lemma wt_add (χT χN : ℝ → ℝ) (s : ℝ) (u v : ℂ × ℂ) : wt χT χN s (u + v) = wt χT χN s u + wt χT χN s v := by
  simp only [wt, Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk]

private lemma wt_sub (χT χN : ℝ → ℝ) (s : ℝ) (u v : ℂ × ℂ) : wt χT χN s (u - v) = wt χT χN s u - wt χT χN s v := by
  simp only [wt, Prod.fst_sub, Prod.snd_sub, mul_sub, Prod.mk_sub_mk]

/-- The derivative vector in the `t` direction. -/
private noncomputable def tv (χT χN : ℝ → ℝ) (q : ℝ × ℝ) (a3 b3 : ℂ) : ℂ × ℂ :=
  (((2 * π : ℝ) : ℂ) * Complex.I * cylInf q.1 q.2 + (Real.exp (χT q.1) : ℂ) * a3, (Real.exp (χN q.1) : ℂ) * b3)

private lemma qPoint_sub (J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (χT χN β : ℝ → ℝ) (x : QDom) (q : ℝ × ℝ) :
    qPoint J' χT χN β x q - qPoint J χT χN β x q =
      wt χT χN q.1 ((J' - J) (bp χT χN β q x.2.1 (vecToC ((x.1 : Triple 1 4).1 q)) (vecToC ((x.2.2 : Triple 1 4).1 q)))
        (tv χT χN q (vecToC ((x.1 : Triple 1 4).2.2 q)) (vecToC ((x.2.2 : Triple 1 4).2.2 q)))) := by
  simp only [qPoint, wt, bp, tv, Pi.sub_apply, ContinuousLinearMap.sub_apply, Prod.mk_sub_mk, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  ext1 <;> ring

private lemma norm_vecToC (a : Vec 1) : ‖vecToC a‖ = ‖a‖ := by
  have h : ‖vecToC a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [vecToC, Fintype.sum_sum_type, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private lemma vecToC_cToVec (z : ℂ) : vecToC (cToVec z) = z := by
  apply Complex.ext <;> simp [cToVec, vecToC]

private lemma norm_cToVec (z : ℂ) : ‖cToVec z‖ = ‖z‖ := by rw [← norm_vecToC, vecToC_cToVec]

private lemma vecToC_sub (a b : Vec 1) : vecToC (a - b) = vecToC a - vecToC b := by
  apply Complex.ext <;> simp [vecToC]

private lemma cToVec_sub (a b : ℂ) : cToVec (a - b) = cToVec a - cToVec b := by
  ext i; rcases i with i | i <;> simp [cToVec]

private lemma norm_cylInf (s t : ℝ) : ‖cylInf s t‖ = Real.exp (2 * π * s) := by
  unfold cylInf ccwLoop
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma cont_cyl : Continuous (fun q : ℝ × ℝ => cylInf q.1 q.2) := by
  unfold cylInf ccwLoop; fun_prop

private def H1 (ρ lam η : ℝ) (D : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop :=
  ∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ, ‖(D (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖(D (z, w) (a, b)).2‖ ≤
    η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)

private def H2 (ρ lam η : ℝ) (D : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop :=
  ∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
    ‖((D (z, w) - D (z', w')) (a, b)).1‖ / (1 + ‖z‖) + ‖((D (z, w) - D (z', w')) (a, b)).2‖ ≤
      η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) * (‖a‖ / (1 + ‖z‖)) +
        (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)

/-- The two pointwise bounds. -/
private lemma pw (ρ lam δ δT : ℝ) (hρ : 0 < ρ) (hlam : lam < δ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ m₀ C κ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ 0 < C ∧ 0 < κ ∧
      (∀ (q : ℝ × ℝ) (c a1 b1 : ℂ), ‖c‖ ≤ m₀ → ‖a1‖ ≤ m₀ → ‖b1‖ ≤ m₀ → ‖(bp χT χN β q c a1 b1).2‖ < ρ) ∧
      ∀ (η : ℝ) (_ : 0 ≤ η) (D : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), H1 ρ lam η D → H2 ρ lam η D →
        (∀ (q : ℝ × ℝ) (c a1 b1 : ℂ), ‖c‖ ≤ m₀ → ‖a1‖ ≤ m₀ → ‖b1‖ ≤ m₀ → ∀ (A α bb : ℝ) (y : ℂ × ℂ), 0 ≤ A → 0 ≤ α → 0 ≤ bb →
          ‖y.1‖ ≤ A * ‖cylInf q.1 q.2‖ + Real.exp (χT q.1) * α → ‖y.2‖ ≤ Real.exp (χN q.1) * bb →
          ‖wt χT χN q.1 (D (bp χT χN β q c a1 b1) y)‖ ≤ C * η * (A * (Real.exp (-(κ * |q.1|)) + ‖b1‖) + α + bb)) ∧
        ∀ (q : ℝ × ℝ) (c a1 b1 c' a1' b1' : ℂ), ‖c‖ ≤ m₀ → ‖a1‖ ≤ m₀ → ‖b1‖ ≤ m₀ → ‖c'‖ ≤ m₀ → ‖a1'‖ ≤ m₀ → ‖b1'‖ ≤ m₀ →
          ∀ (A α bb : ℝ) (y : ℂ × ℂ), 0 ≤ A → 0 ≤ α → 0 ≤ bb →
          ‖y.1‖ ≤ A * ‖cylInf q.1 q.2‖ + Real.exp (χT q.1) * α → ‖y.2‖ ≤ Real.exp (χN q.1) * bb →
          ‖wt χT χN q.1 ((D (bp χT χN β q c a1 b1) - D (bp χT χN β q c' a1' b1')) y)‖ ≤
            C * η * (‖a1 - a1'‖ * (A + α + bb) + ‖c - c'‖ * (A * Real.exp (-(κ * |q.1|)) + α + bb) +
              ‖b1 - b1'‖ * (A + α + bb)) := by
  obtain ⟨K, κ, hK, hκ, hw⟩ := weights lam δ δT hlam hδ hδT χT χN β hχT hχN hβ
  have hK0 : 0 < K := by linarith
  set m₀ := min (1 / (8 * K)) (ρ / (4 * K)) with hm₀
  have hm0 : 0 < m₀ := lt_min (by positivity) (by positivity)
  have hm8 : K * m₀ ≤ 1 / 8 := by
    calc K * m₀ ≤ K * (1 / (8 * K)) := by gcongr; exact min_le_left _ _
      _ = 1 / 8 := by field_simp
  have hmρ : K * m₀ ≤ ρ / 4 := by
    calc K * m₀ ≤ K * (ρ / (4 * K)) := by gcongr; exact min_le_right _ _
      _ = ρ / 4 := by field_simp
  have hm1 : m₀ ≤ 1 := by nlinarith
  set c₂ : ℝ := 2 ^ (-(lam / (2 * π))) with hc₂
  have hlp : lam / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hc₂1 : 1 ≤ c₂ := Real.one_le_rpow (by norm_num) (by linarith)
  have hc₂0 : 0 < c₂ := by linarith
  have hbv : ∀ (q : ℝ × ℝ) (c a1 b1 : ℂ), ‖(bp χT χN β q c a1 b1).2‖ ≤ |β q.1| * ‖c‖ + Real.exp (χN q.1) * ‖b1‖ := by
    intro q c a1 b1
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbρ : ∀ (q : ℝ × ℝ) (c a1 b1 : ℂ), ‖c‖ ≤ m₀ → ‖a1‖ ≤ m₀ → ‖b1‖ ≤ m₀ → ‖(bp χT χN β q c a1 b1).2‖ < ρ := by
    intro q c a1 b1 h1 _ h3
    obtain ⟨-, -, -, -, -, -, w7, w8⟩ := hw q.1
    calc _ ≤ |β q.1| * ‖c‖ + Real.exp (χN q.1) * ‖b1‖ := hbv q c a1 b1
      _ ≤ K * m₀ + K * m₀ := by gcongr
      _ < ρ := by linarith
  -- comparison of `1 + ‖ψ‖` with `R`
  have hbr : ∀ (q : ℝ × ℝ) (c a1 b1 : ℂ), ‖a1‖ ≤ m₀ →
      7 / 8 * (1 + Real.exp (2 * π * q.1)) ≤ 1 + ‖(bp χT χN β q c a1 b1).1‖ ∧
      1 + ‖(bp χT χN β q c a1 b1).1‖ ≤ 2 * (1 + Real.exp (2 * π * q.1)) := by
    intro q c a1 b1 h
    obtain ⟨w1, -⟩ := hw q.1
    have h1 : ‖(Real.exp (χT q.1) : ℂ) * a1‖ ≤ 1 / 8 * (1 + Real.exp (2 * π * q.1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (χT q.1) * ‖a1‖ ≤ K * (1 + Real.exp (2 * π * q.1)) * m₀ := by gcongr
        _ = K * m₀ * (1 + Real.exp (2 * π * q.1)) := by ring
        _ ≤ _ := by gcongr
    have h2 := norm_add_le (cylInf q.1 q.2) ((Real.exp (χT q.1) : ℂ) * a1)
    have h3 := norm_sub_le (cylInf q.1 q.2 + (Real.exp (χT q.1) : ℂ) * a1) ((Real.exp (χT q.1) : ℂ) * a1)
    rw [add_sub_cancel_right] at h3
    rw [norm_cylInf] at h2 h3
    have hp := Real.exp_pos (2 * π * q.1)
    constructor
    · show _ ≤ 1 + ‖cylInf q.1 q.2 + (Real.exp (χT q.1) : ℂ) * a1‖; linarith
    · show 1 + ‖cylInf q.1 q.2 + (Real.exp (χT q.1) : ℂ) * a1‖ ≤ _; linarith
  -- weights of the output
  have hout : ∀ (q : ℝ × ℝ) (r : ℝ) (u : ℂ × ℂ), 0 < r → r ≤ 2 * (1 + Real.exp (2 * π * q.1)) →
      ‖wt χT χN q.1 u‖ ≤ 2 * K * (Real.exp (-χN q.1) * (‖u.1‖ / r + ‖u.2‖)) := by
    intro q r u hr0 hr
    obtain ⟨-, w2, -⟩ := hw q.1
    have he := Real.exp_pos (-χN q.1)
    have hd : 0 ≤ ‖u.1‖ / r := by positivity
    refine max_le ?_ ?_
    · show ‖(Real.exp (-χT q.1) : ℂ) * u.1‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-χT q.1) * ‖u.1‖ = Real.exp (-χT q.1) * r * (‖u.1‖ / r) := by field_simp
        _ ≤ Real.exp (-χT q.1) * (2 * (1 + Real.exp (2 * π * q.1))) * (‖u.1‖ / r) := by gcongr
        _ = 2 * (Real.exp (-χT q.1) * (1 + Real.exp (2 * π * q.1))) * (‖u.1‖ / r) := by ring
        _ ≤ 2 * (K * Real.exp (-χN q.1)) * (‖u.1‖ / r) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ 2 * K * Real.exp (-χN q.1) * ‖u.2‖ := by positivity
          linarith
    · show ‖(Real.exp (-χN q.1) : ℂ) * u.2‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
      have h1 : Real.exp (-χN q.1) * ‖u.2‖ ≤ Real.exp (-χN q.1) * (‖u.1‖ / r + ‖u.2‖) := by gcongr; linarith
      have h2 : 0 ≤ Real.exp (-χN q.1) * (‖u.1‖ / r + ‖u.2‖) := by positivity
      nlinarith
  have hrl : ∀ (s r : ℝ), 7 / 8 * (1 + Real.exp (2 * π * s)) ≤ r →
      r ^ (lam / (2 * π)) ≤ c₂ * (1 + Real.exp (2 * π * s)) ^ (lam / (2 * π)) := by
    intro s r hr
    have hp := Real.exp_pos (2 * π * s)
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + Real.exp (2 * π * s)) / 2) (by linarith : (1 + Real.exp (2 * π * s)) / 2 ≤ r) hlp
    refine h1.trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by norm_num), hc₂, Real.rpow_neg (by norm_num)]
    ring
  have hee : ∀ s, Real.exp (-χN s) * Real.exp (χN s) = 1 := fun s => by rw [← Real.exp_add]; simp
  refine ⟨m₀, 80 * c₂ * K ^ 3, κ, hm0, hm1, by positivity, hκ, hbρ, fun η hη D hD1 hD2 => ⟨?_, ?_⟩⟩
  · intro q c a1 b1 hc ha1 hb1 A α bb y hA hα hbb hy1 hy2
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hw q.1
    obtain ⟨r1, r2⟩ := hbr q c a1 b1 ha1
    set ψ := (bp χT χN β q c a1 b1).1 with hψ
    set v := (bp χT χN β q c a1 b1).2 with hv
    have hp := Real.exp_pos (2 * π * q.1)
    have hr0 : 0 < 1 + ‖ψ‖ := by positivity
    have h1 := hD1 ψ v (hbρ q c a1 b1 hc ha1 hb1) y.1 y.2
    have h2 := hout q (1 + ‖ψ‖) (D (bp χT χN β q c a1 b1) y) hr0 r2
    rw [norm_cylInf] at hy1
    have h3 := realA (K := K) (R := 1 + Real.exp (2 * π * q.1)) (Z := Real.exp (2 * π * q.1)) (e := Real.exp (-χN q.1))
      (Rl := (1 + Real.exp (2 * π * q.1)) ^ (lam / (2 * π))) (eT := Real.exp (χT q.1)) (eN := Real.exp (χN q.1)) (B := |β q.1|)
      (h := Real.exp (-(κ * |q.1|))) hK (by positivity) hp.le (by linarith) (Real.exp_pos _) (by positivity) (Real.exp_pos _)
      (Real.exp_pos _) (abs_nonneg _) (Real.exp_pos _).le (hee _) w1 w3 w4 w5 w6 hA (norm_nonneg c) (hc.trans hm1)
      (norm_nonneg b1) (hb1.trans hm1) hα hc₂1 (by linarith : (1 + Real.exp (2 * π * q.1)) / 2 ≤ 1 + ‖ψ‖) (by positivity) (hrl q.1 _ r1)
      (norm_nonneg v) ((hbv q c a1 b1).trans (by
        have : 0 ≤ |β q.1| * ‖c‖ + Real.exp (χN q.1) * ‖b1‖ := by positivity
        linarith)) (norm_nonneg y.1) hy1 hy2
    replace h3 := h3.resolve_right (not_lt.2 hbb)
    rw [mul_zero, add_zero] at h3
    have hX : 0 ≤ A * (Real.exp (-(κ * |q.1|)) + ‖b1‖) + α + bb := by positivity
    calc _ ≤ _ := h2
      _ ≤ 2 * K * (Real.exp (-χN q.1) * (η * (((1 + ‖ψ‖) ^ (lam / (2 * π)) + ‖v‖) * (‖y.1‖ / (1 + ‖ψ‖)) + ‖y.2‖))) := by
          gcongr
      _ = 2 * K * η * (Real.exp (-χN q.1) * (((1 + ‖ψ‖) ^ (lam / (2 * π)) + ‖v‖) * (‖y.1‖ / (1 + ‖ψ‖)) + ‖y.2‖)) := by ring
      _ ≤ 2 * K * η * (10 * c₂ * K * (A * (Real.exp (-(κ * |q.1|)) + ‖b1‖) + α + bb)) := by gcongr
      _ = 20 * c₂ * K ^ 2 * η * (A * (Real.exp (-(κ * |q.1|)) + ‖b1‖) + α + bb) := by ring
      _ ≤ _ := by
          have : 20 * c₂ * K ^ 2 ≤ 80 * c₂ * K ^ 3 := by
            have : c₂ * K ^ 2 ≤ c₂ * K ^ 3 := by gcongr <;> first | exact hK | norm_num
            nlinarith [show 0 ≤ c₂ * K ^ 3 by positivity]
          gcongr
  · intro q c a1 b1 c' a1' b1' hc ha1 hb1 hc' ha1' hb1' A α bb y hA hα hbb hy1 hy2
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hw q.1
    obtain ⟨r1, r2⟩ := hbr q c a1 b1 ha1
    set ψ := (bp χT χN β q c a1 b1).1 with hψ
    set v := (bp χT χN β q c a1 b1).2 with hv
    set ψ' := (bp χT χN β q c' a1' b1').1 with hψ'
    set v' := (bp χT χN β q c' a1' b1').2 with hv'
    have hp := Real.exp_pos (2 * π * q.1)
    have hr0 : 0 < 1 + ‖ψ‖ := by positivity
    have hdz : ‖ψ - ψ'‖ ≤ Real.exp (χT q.1) * ‖a1 - a1'‖ := by
      have : ψ - ψ' = (Real.exp (χT q.1) : ℂ) * (a1 - a1') := by simp only [hψ, hψ', bp]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hdw : ‖v - v'‖ ≤ |β q.1| * ‖c - c'‖ + Real.exp (χN q.1) * ‖b1 - b1'‖ := by
      have : v - v' = (β q.1 : ℂ) * (c - c') + (Real.exp (χN q.1) : ℂ) * (b1 - b1') := by simp only [hv, hv', bp]; ring
      rw [this]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hclose : ‖ψ - ψ'‖ ≤ (1 + ‖ψ‖) / 2 := by
      have h1 : ‖a1 - a1'‖ ≤ 2 * m₀ := (norm_sub_le _ _).trans (by linarith)
      calc ‖ψ - ψ'‖ ≤ K * (1 + Real.exp (2 * π * q.1)) * (2 * m₀) := hdz.trans (by gcongr)
        _ = 2 * (K * m₀) * (1 + Real.exp (2 * π * q.1)) := by ring
        _ ≤ 2 * (1 / 8) * (1 + Real.exp (2 * π * q.1)) := by gcongr
        _ ≤ _ := by linarith
    have h1 := hD2 ψ v ψ' v' (hbρ q c a1 b1 hc ha1 hb1) (hbρ q c' a1' b1' hc' ha1' hb1') hclose y.1 y.2
    have h2 := hout q (1 + ‖ψ‖) ((D (bp χT χN β q c a1 b1) - D (bp χT χN β q c' a1' b1')) y) hr0 r2
    rw [norm_cylInf] at hy1
    have hVV : ‖v‖ + ‖v'‖ ≤ 2 * (|β q.1| * max ‖c‖ ‖c'‖ + Real.exp (χN q.1) * max ‖b1‖ ‖b1'‖) := by
      have e1 := hbv q c a1 b1
      have e2 := hbv q c' a1' b1'
      have f1 : |β q.1| * ‖c‖ ≤ |β q.1| * max ‖c‖ ‖c'‖ := by gcongr; exact le_max_left _ _
      have f2 : |β q.1| * ‖c'‖ ≤ |β q.1| * max ‖c‖ ‖c'‖ := by gcongr; exact le_max_right _ _
      have f3 : Real.exp (χN q.1) * ‖b1‖ ≤ Real.exp (χN q.1) * max ‖b1‖ ‖b1'‖ := by gcongr; exact le_max_left _ _
      have f4 : Real.exp (χN q.1) * ‖b1'‖ ≤ Real.exp (χN q.1) * max ‖b1‖ ‖b1'‖ := by gcongr; exact le_max_right _ _
      linarith
    have h3 := realB (K := K) (R := 1 + Real.exp (2 * π * q.1)) (Z := Real.exp (2 * π * q.1)) (e := Real.exp (-χN q.1))
      (Rl := (1 + Real.exp (2 * π * q.1)) ^ (lam / (2 * π))) (eT := Real.exp (χT q.1)) (eN := Real.exp (χN q.1)) (B := |β q.1|)
      (h := Real.exp (-(κ * |q.1|))) hK (by positivity) hp.le (by linarith) (Real.exp_pos _) (by positivity) (Real.exp_pos _)
      (Real.exp_pos _) (abs_nonneg _) (Real.exp_pos _).le (hee _) w8 w7 w1 w3 w5 w6 hA (le_max_of_le_left (norm_nonneg c))
      (max_le (hc.trans hm1) (hc'.trans hm1)) (le_max_of_le_left (norm_nonneg b1)) (max_le (hb1.trans hm1) (hb1'.trans hm1))
      hα hbb hc₂1 (by linarith : (1 + Real.exp (2 * π * q.1)) / 2 ≤ 1 + ‖ψ‖) (by positivity) (hrl q.1 _ r1)
      (by positivity) hVV (norm_nonneg y.1) hy1 (norm_nonneg y.2) hy2 (norm_nonneg (a1 - a1')) (norm_nonneg (b1 - b1'))
      (norm_nonneg (c - c')) (norm_nonneg _) hdz (norm_nonneg _) hdw
    calc _ ≤ _ := h2
      _ ≤ 2 * K * (Real.exp (-χN q.1) * (η * ((((1 + ‖ψ‖) ^ (lam / (2 * π)) + (‖v‖ + ‖v'‖)) * (‖ψ - ψ'‖ / (1 + ‖ψ‖)) + ‖v - v'‖) *
            (‖y.1‖ / (1 + ‖ψ‖)) + (‖ψ - ψ'‖ / (1 + ‖ψ‖) + ‖v - v'‖) * ‖y.2‖))) := by
          gcongr
      _ = 2 * K * η * (Real.exp (-χN q.1) * ((((1 + ‖ψ‖) ^ (lam / (2 * π)) + (‖v‖ + ‖v'‖)) * (‖ψ - ψ'‖ / (1 + ‖ψ‖)) + ‖v - v'‖) *
            (‖y.1‖ / (1 + ‖ψ‖)) + (‖ψ - ψ'‖ / (1 + ‖ψ‖) + ‖v - v'‖) * ‖y.2‖)) := by ring
      _ ≤ 2 * K * η * (40 * c₂ * K ^ 2 * (‖a1 - a1'‖ * (A + α + bb) + ‖c - c'‖ * (A * Real.exp (-(κ * |q.1|)) + α + bb) +
              ‖b1 - b1'‖ * (A + α + bb))) := by gcongr
      _ = _ := by ring

end CJP2

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

namespace CJP2

/-- The pointwise norm of an `L⁴` class as an `L⁴` class. -/
private noncomputable def nT (w : LpCyl 1 4) : Lp ℝ 4 cylMeasure := (Lp.memLp w).norm.toLp _

private lemma nT_norm (w : LpCyl 1 4) : ‖nT w‖ = ‖w‖ := by
  unfold nT
  rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]

private lemma nT_coe (w : LpCyl 1 4) : nT w =ᵐ[cylMeasure] fun q => ‖w q‖ := MemLp.coeFn_toLp _

/-- Representatives of the first components with a uniform bound. -/
private lemma reps : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ w : ↥(W1p 4 1), ∃ g : ℝ × ℝ → Vec 1, Continuous g ∧
    ((w : Triple 1 4).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] g ∧ ∀ q, ‖g q‖ ≤ C₀ * ‖w‖ := by
  obtain ⟨C, hC⟩ := exists_continuous_representative_of_mem_W1p 4 (by norm_num) (by simp) 1
  refine ⟨max C 1, by positivity, fun w => ?_⟩
  obtain ⟨⟨g, hg, hper, hae⟩, h2⟩ := hC w w.2
  refine ⟨g, hg, hae, fun q => ((h2 g hg hper hae).1 q).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

private lemma arith (C η L C₀ dn D1 D2 D3 D4 Dc α bb h X : ℝ) (hL : L = 2 * π + 2) (hCη : 0 ≤ C * η) (hC₀ : 0 ≤ C₀)
    (hd : 0 ≤ dn) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (n3 : 0 ≤ D3) (n4 : 0 ≤ D4) (n5 : 0 ≤ α) (n6 : 0 ≤ bb) (nh : 0 ≤ h)
    (hc : Dc ≤ dn) (i5 : D1 ≤ C₀ * dn) (i6 : D2 ≤ C₀ * dn) :
    C * η * (0 * (h + X) + D3 + D4) +
      C * η * (D1 * (2 * π + α + bb) + Dc * (2 * π * h + α + bb) + D2 * (2 * π + α + bb)) ≤
    C * η * L * (D1 + D2 + D3 + D4) + C * η * (L + 3 * (C₀ + 1)) * dn * (h + α + bb) := by
  have hpi := Real.pi_pos
  have j1 : D1 * (α + bb) ≤ C₀ * dn * (α + bb) := by gcongr
  have j2 : D2 * (α + bb) ≤ C₀ * dn * (α + bb) := by gcongr
  have j3 : Dc * (2 * π * h + α + bb) ≤ dn * (2 * π * h + α + bb) := by gcongr
  have j4 : D3 + D4 + (D1 * (2 * π + α + bb) + Dc * (2 * π * h + α + bb) + D2 * (2 * π + α + bb)) ≤
      L * (D1 + D2 + D3 + D4) + (L + 3 * (C₀ + 1)) * dn * (h + α + bb) := by
    rw [hL]
    have o1 : 0 ≤ dn * h := by positivity
    have o2 : 0 ≤ dn * α := by positivity
    have o3 : 0 ≤ dn * bb := by positivity
    have o4 : 0 ≤ C₀ * (dn * h) := by positivity
    have o5 : 0 ≤ C₀ * (dn * α) := by positivity
    have o6 : 0 ≤ C₀ * (dn * bb) := by positivity
    have o7 : 0 ≤ π * D3 := by positivity
    have o8 : 0 ≤ π * D4 := by positivity
    have o9 : 0 ≤ π * (dn * α) := by positivity
    have o10 : 0 ≤ π * (dn * bb) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left j4 hCη
  linarith

set_option maxHeartbeats 4000000 in
private theorem op (ρ lam δ δT : ℝ) (hρ : 0 < ρ) (hlam : lam < δ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∃ K > 0, ∀ (J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      ContinuousOn J (univ ×ˢ ball (0 : ℂ) ρ) → ContinuousOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      ∀ η : ℝ, 0 ≤ η → H1 ρ lam η (J' - J) → H2 ρ lam η (J' - J) →
      ∃ N : QDom → LpCyl 1 4 × LpCyl 1 4, ‖N 0‖ ≤ K * η ∧
        (∀ x ∈ ball (0 : QDom) ε, ∀ y ∈ ball (0 : QDom) ε, ‖N x - N y‖ ≤ K * η * ‖x - y‖) ∧
        ∀ x ∈ ball (0 : QDom) ε,
          (((N x).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).1) ∧
          (((N x).2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).2) := by
  obtain ⟨m₀, C, κ, hm0, hm1, hC, hκ, hbρ, hpw⟩ := pw ρ lam δ δT hρ hlam hδ hδT χT χN β hχT hχN hβ
  obtain ⟨C₀, hC₀, hrep⟩ := reps
  -- the fixed decaying function
  have hHm : MemLp (fun q : ℝ × ℝ => Real.exp (-(κ * |q.1|))) 4 cylMeasure := by
    refine memLp_four_of_exp_bound _ (by fun_prop) 1 κ hκ fun s t => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  set Hh : Lp ℝ 4 cylMeasure := hHm.toLp _ with hHh
  have hHc : Hh =ᵐ[cylMeasure] fun q => Real.exp (-(κ * |q.1|)) := hHm.coeFn_toLp
  set ε := min (m₀ / (C₀ + 1)) 1 with hε
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  set L := 2 * π + 2 with hL
  have hpi := Real.pi_pos
  set K := C * (L * (‖Hh‖ + 1)) + C * (2 + (L + 3 * (C₀ + 1)) * (‖Hh‖ + 2) + L * C₀) * 8 with hK
  have hKp : 0 < K := by positivity
  refine ⟨ε, hε0, K, hKp, fun J J' hJc hJ'c η hη hH1 hH2 => ?_⟩
  obtain ⟨pA, pB⟩ := hpw η hη (J' - J) hH1 hH2
  -- the pointwise function
  set P : QDom → ℝ × ℝ → ℂ × ℂ := fun x q => qPoint J' χT χN β x q - qPoint J χT χN β x q with hP
  have hn1 : ∀ x : QDom, ‖x.1‖ ≤ ‖x‖ := fun x => norm_fst_le x
  have hn2 : ∀ x : QDom, ‖x.2.1‖ ≤ ‖x‖ := fun x => (norm_fst_le x.2).trans (norm_snd_le x)
  have hn3 : ∀ x : QDom, ‖x.2.2‖ ≤ ‖x‖ := fun x => (norm_snd_le x.2).trans (norm_snd_le x)
  have hεC : ∀ x ∈ ball (0 : QDom) ε, C₀ * ‖x‖ ≤ m₀ ∧ ‖x‖ ≤ m₀ ∧ ‖x‖ ≤ 1 := by
    intro x hx
    have h1 : ‖x‖ ≤ m₀ / (C₀ + 1) := (mem_ball_zero_iff.1 hx).le.trans (min_le_left _ _)
    have h2 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h3 := norm_nonneg x
    have h4 : 0 ≤ ‖x‖ * C₀ := by positivity
    exact ⟨by linarith, by linarith, h2⟩
  have hae : ∀ w : ↥(W1p 4 1), ∀ᵐ q ∂cylMeasure, ‖vecToC ((w : Triple 1 4).1 q)‖ ≤ C₀ * ‖w‖ := by
    intro w
    obtain ⟨g, -, h1, h2⟩ := hrep w
    filter_upwards [h1] with q hq
    rw [hq, norm_vecToC]; exact h2 q
  have hvt : ∀ (q : ℝ × ℝ) (a3 b3 : Vec 1), ‖(tv χT χN q (vecToC a3) (vecToC b3)).1‖ ≤
      (2 * π) * ‖cylInf q.1 q.2‖ + Real.exp (χT q.1) * ‖a3‖ ∧
      ‖(tv χT χN q (vecToC a3) (vecToC b3)).2‖ ≤ Real.exp (χN q.1) * ‖b3‖ := by
    intro q a3 b3
    constructor
    · refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, norm_vecToC,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), mul_one]
    · refine le_of_eq ?_
      show ‖(Real.exp (χN q.1) : ℂ) * vecToC b3‖ = _
      rw [norm_mul, Complex.norm_real, norm_vecToC, Real.norm_of_nonneg (Real.exp_pos _).le]
  -- measurability
  have hmeas : ∀ x ∈ ball (0 : QDom) ε, AEStronglyMeasurable (P x) cylMeasure := by
    intro x hx
    obtain ⟨e1, e2, -⟩ := hεC x hx
    obtain ⟨g1, hg1, ha1, hb1⟩ := hrep x.1
    obtain ⟨g2, hg2, ha2, hb2⟩ := hrep x.2.2
    have hvc : Continuous vecToC := by
      have : vecToC = fun a : Vec 1 => ((a (Sum.inl 0) : ℝ) : ℂ) + ((a (Sum.inr 0) : ℝ) : ℂ) * Complex.I := by
        funext a; apply Complex.ext <;> simp [vecToC]
      rw [this]; fun_prop
    have hexp : ∀ {χ : ℝ → ℝ}, Continuous χ → Continuous fun q : ℝ × ℝ => (Real.exp (χ q.1) : ℂ) := fun h =>
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (h.comp continuous_fst))
    have hbc : Continuous fun q : ℝ × ℝ => bp χT χN β q x.2.1 (vecToC (g1 q)) (vecToC (g2 q)) := by
      refine (cont_cyl.add ((hexp hχT.1.continuous).mul (hvc.comp hg1))).prodMk ?_
      exact ((Complex.continuous_ofReal.comp (hβ.1.continuous.comp continuous_fst)).mul continuous_const).add
        ((hexp hχN.1.continuous).mul (hvc.comp hg2))
    have hin : ∀ q, bp χT χN β q x.2.1 (vecToC (g1 q)) (vecToC (g2 q)) ∈ univ ×ˢ ball (0 : ℂ) ρ := fun q =>
      ⟨mem_univ _, mem_ball_zero_iff.2 (hbρ q _ _ _ ((hn2 x).trans e2)
        (by rw [norm_vecToC]; exact (hb1 q).trans ((mul_le_mul_of_nonneg_left (hn1 x) hC₀.le).trans e1))
        (by rw [norm_vecToC]; exact (hb2 q).trans ((mul_le_mul_of_nonneg_left (hn3 x) hC₀.le).trans e1)))⟩
    have hDc : Continuous fun q : ℝ × ℝ => (J' - J) (bp χT χN β q x.2.1 (vecToC (g1 q)) (vecToC (g2 q))) :=
      (hJ'c.sub hJc).comp_continuous hbc hin
    have htm : AEStronglyMeasurable (fun q : ℝ × ℝ => tv χT χN q (vecToC ((x.1 : Triple 1 4).2.2 q))
        (vecToC ((x.2.2 : Triple 1 4).2.2 q))) cylMeasure := by
      have m1 := hvc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (x.1 : Triple 1 4).2.2)
      have m2 := hvc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (x.2.2 : Triple 1 4).2.2)
      refine AEStronglyMeasurable.prodMk ?_ ?_
      · exact ((continuous_const.mul cont_cyl).aestronglyMeasurable).add ((hexp hχT.1.continuous).aestronglyMeasurable.mul m1)
      · exact (hexp hχN.1.continuous).aestronglyMeasurable.mul m2
    have hap : AEStronglyMeasurable (fun q : ℝ × ℝ => ((J' - J) (bp χT χN β q x.2.1 (vecToC (g1 q)) (vecToC (g2 q))))
        (tv χT χN q (vecToC ((x.1 : Triple 1 4).2.2 q)) (vecToC ((x.2.2 : Triple 1 4).2.2 q)))) cylMeasure :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hDc.aestronglyMeasurable.prodMk htm)
    have hw : AEStronglyMeasurable (fun q : ℝ × ℝ => wt χT χN q.1 (((J' - J) (bp χT χN β q x.2.1 (vecToC (g1 q)) (vecToC (g2 q))))
        (tv χT χN q (vecToC ((x.1 : Triple 1 4).2.2 q)) (vecToC ((x.2.2 : Triple 1 4).2.2 q))))) cylMeasure := by
      refine AEStronglyMeasurable.prodMk ?_ ?_
      · exact (hexp hχT.1.continuous.neg).aestronglyMeasurable.mul (continuous_fst.comp_aestronglyMeasurable hap)
      · exact (hexp hχN.1.continuous.neg).aestronglyMeasurable.mul (continuous_snd.comp_aestronglyMeasurable hap)
    refine hw.congr ?_
    filter_upwards [ha1, ha2] with q h1 h2
    simp only [hP]
    rw [qPoint_sub, h1, h2]
  -- the size of one value
  set G₁ : QDom → Lp ℝ 4 cylMeasure := fun x => (C * η) • ((2 * π) • (Hh + nT (x.2.2 : Triple 1 4).1) +
    nT (x.1 : Triple 1 4).2.2 + nT (x.2.2 : Triple 1 4).2.2) with hG₁
  have hbd1 : ∀ x ∈ ball (0 : QDom) ε, ∀ᵐ q ∂cylMeasure, ‖P x q‖ ≤ G₁ x q := by
    intro x hx
    obtain ⟨e1, e2, -⟩ := hεC x hx
    filter_upwards [hae x.1, hae x.2.2, hHc, nT_coe (x.2.2 : Triple 1 4).1, nT_coe (x.1 : Triple 1 4).2.2,
      nT_coe (x.2.2 : Triple 1 4).2.2, Lp.coeFn_smul (C * η) ((2 * π) • (Hh + nT (x.2.2 : Triple 1 4).1) +
        nT (x.1 : Triple 1 4).2.2 + nT (x.2.2 : Triple 1 4).2.2),
      Lp.coeFn_add ((2 * π) • (Hh + nT (x.2.2 : Triple 1 4).1) + nT (x.1 : Triple 1 4).2.2) (nT (x.2.2 : Triple 1 4).2.2),
      Lp.coeFn_add ((2 * π) • (Hh + nT (x.2.2 : Triple 1 4).1)) (nT (x.1 : Triple 1 4).2.2),
      Lp.coeFn_smul (2 * π) (Hh + nT (x.2.2 : Triple 1 4).1), Lp.coeFn_add Hh (nT (x.2.2 : Triple 1 4).1)]
      with q h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5
    simp only [hG₁]
    rw [k1, Pi.smul_apply, k2, Pi.add_apply, k3, Pi.add_apply, k4, Pi.smul_apply, k5, Pi.add_apply, h3, h4, h5, h6]
    simp only [hP, smul_eq_mul]
    rw [qPoint_sub]
    have := pA q x.2.1 _ _ ((hn2 x).trans e2) (h1.trans ((mul_le_mul_of_nonneg_left (hn1 x) hC₀.le).trans e1))
      (h2.trans ((mul_le_mul_of_nonneg_left (hn3 x) hC₀.le).trans e1)) (2 * π) ‖(x.1 : Triple 1 4).2.2 q‖
      ‖(x.2.2 : Triple 1 4).2.2 q‖ _ (by positivity) (norm_nonneg _) (norm_nonneg _) (hvt q _ _).1 (hvt q _ _).2
    rwa [norm_vecToC] at this
  have hcv : Continuous cToVec := by
    unfold cToVec
    refine (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  have hm1' : ∀ x ∈ ball (0 : QDom) ε, MemLp (fun q => cToVec (P x q).1) 4 cylMeasure := by
    intro x hx
    refine MemLp.mono' (Lp.memLp (G₁ x)) (hcv.comp_aestronglyMeasurable (continuous_fst.comp_aestronglyMeasurable (hmeas x hx))) ?_
    filter_upwards [hbd1 x hx] with q hq
    rw [norm_cToVec]; exact (norm_fst_le _).trans hq
  have hm2' : ∀ x ∈ ball (0 : QDom) ε, MemLp (fun q => cToVec (P x q).2) 4 cylMeasure := by
    intro x hx
    refine MemLp.mono' (Lp.memLp (G₁ x)) (hcv.comp_aestronglyMeasurable (continuous_snd.comp_aestronglyMeasurable (hmeas x hx))) ?_
    filter_upwards [hbd1 x hx] with q hq
    rw [norm_cToVec]; exact (norm_snd_le _).trans hq
  classical
  refine ⟨fun x => if hx : x ∈ ball (0 : QDom) ε then ((hm1' x hx).toLp _, (hm2' x hx).toLp _) else 0, ?_, ?_, ?_⟩
  · have h0 : (0 : QDom) ∈ ball (0 : QDom) ε := mem_ball_self hε0
    have hG0 : ‖G₁ 0‖ ≤ K * η := by
      have z1 : ‖nT ((0 : QDom).2.2 : Triple 1 4).1‖ = 0 := by rw [nT_norm]; simp
      have z2 : ‖nT ((0 : QDom).1 : Triple 1 4).2.2‖ = 0 := by rw [nT_norm]; simp
      have z3 : ‖nT ((0 : QDom).2.2 : Triple 1 4).2.2‖ = 0 := by rw [nT_norm]; simp
      rw [norm_eq_zero] at z1 z2 z3
      simp only [hG₁]
      rw [z1, z2, z3, add_zero, add_zero, add_zero, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      have h1 : 2 * π * ‖Hh‖ ≤ L * (‖Hh‖ + 1) := by rw [hL]; nlinarith [norm_nonneg Hh]
      have h2 : C * (L * (‖Hh‖ + 1)) ≤ K := by rw [hK]; exact le_add_of_nonneg_right (by positivity)
      calc C * η * (2 * π * ‖Hh‖) ≤ C * η * (L * (‖Hh‖ + 1)) := by gcongr
        _ = C * (L * (‖Hh‖ + 1)) * η := by ring
        _ ≤ _ := by gcongr
    simp only [h0, dif_pos]
    refine (max_le ?_ ?_).trans hG0
    · refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hbd1 0 h0, (hm1' 0 h0).coeFn_toLp] with q hq h1
      rw [h1, norm_cToVec]; exact (norm_fst_le _).trans (hq.trans (le_abs_self _))
    · refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hbd1 0 h0, (hm2' 0 h0).coeFn_toLp] with q hq h1
      rw [h1, norm_cToVec]; exact (norm_snd_le _).trans (hq.trans (le_abs_self _))
  · intro x hx y hy
    obtain ⟨e1, e2, -⟩ := hεC x hx
    obtain ⟨f1, f2, f3⟩ := hεC y hy
    set d := x - y with hd
    have hdn := norm_nonneg d
    set M₁ := C * η * L with hM₁
    set M₂ := C * η * (L + 3 * (C₀ + 1)) * ‖d‖ with hM₂
    set u1 := nT (d.1 : Triple 1 4).1
    set u2 := nT (d.2.2 : Triple 1 4).1
    set u3 := nT (d.1 : Triple 1 4).2.2
    set u4 := nT (d.2.2 : Triple 1 4).2.2
    set u5 := nT (y.1 : Triple 1 4).2.2
    set u6 := nT (y.2.2 : Triple 1 4).2.2
    set G : Lp ℝ 4 cylMeasure := M₁ • (u1 + u2 + u3 + u4) + M₂ • (Hh + u5 + u6) with hG
    have hcomp : ∀ w : ↥(W1p 4 1), ‖(w : Triple 1 4).1‖ ≤ ‖w‖ ∧ ‖(w : Triple 1 4).2.2‖ ≤ ‖w‖ := fun w =>
      ⟨norm_fst_le (w : Triple 1 4), (norm_snd_le (w : Triple 1 4).2).trans (norm_snd_le (w : Triple 1 4))⟩
    have hGn : ‖G‖ ≤ K * η * ‖d‖ := by
      have k1 : ‖u1‖ ≤ ‖d‖ := by rw [nT_norm]; exact (hcomp _).1.trans (hn1 d)
      have k2 : ‖u2‖ ≤ ‖d‖ := by rw [nT_norm]; exact (hcomp _).1.trans (hn3 d)
      have k3 : ‖u3‖ ≤ ‖d‖ := by rw [nT_norm]; exact (hcomp _).2.trans (hn1 d)
      have k4 : ‖u4‖ ≤ ‖d‖ := by rw [nT_norm]; exact (hcomp _).2.trans (hn3 d)
      have k5 : ‖u5‖ ≤ 1 := by rw [nT_norm]; exact ((hcomp _).2.trans (hn1 y)).trans f3
      have k6 : ‖u6‖ ≤ 1 := by rw [nT_norm]; exact ((hcomp _).2.trans (hn3 y)).trans f3
      have l1 : ‖u1 + u2 + u3 + u4‖ ≤ 4 * ‖d‖ := by
        have := norm_add_le (u1 + u2 + u3) u4
        have := norm_add_le (u1 + u2) u3
        have := norm_add_le u1 u2
        linarith
      have l2 : ‖Hh + u5 + u6‖ ≤ ‖Hh‖ + 2 := by
        have := norm_add_le (Hh + u5) u6
        have := norm_add_le Hh u5
        linarith
      have hM₁0 : 0 ≤ M₁ := by positivity
      have hM₂0 : 0 ≤ M₂ := by positivity
      calc ‖G‖ ≤ M₁ * ‖u1 + u2 + u3 + u4‖ + M₂ * ‖Hh + u5 + u6‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hM₁0, Real.norm_of_nonneg hM₂0]
        _ ≤ M₁ * (4 * ‖d‖) + M₂ * (‖Hh‖ + 2) := by gcongr
        _ = (C * (4 * L) + C * ((L + 3 * (C₀ + 1)) * (‖Hh‖ + 2))) * η * ‖d‖ := by rw [hM₁, hM₂]; ring
        _ ≤ K * η * ‖d‖ := by
            gcongr
            rw [hK]
            have i1 : 4 * L ≤ (L + 3 * (C₀ + 1)) * (‖Hh‖ + 2) * 4 := by
              have : L * 1 ≤ (L + 3 * (C₀ + 1)) * (‖Hh‖ + 2) := by
                gcongr
                · linarith
                · linarith [norm_nonneg Hh]
              linarith
            have i2 : 0 ≤ (L + 3 * (C₀ + 1)) * (‖Hh‖ + 2) := by positivity
            have i3 : 0 ≤ L * C₀ := by positivity
            have i4 : 0 ≤ C * (L * (‖Hh‖ + 1)) := by positivity
            have i5 : 4 * L + (L + 3 * (C₀ + 1)) * (‖Hh‖ + 2) ≤ (2 + (L + 3 * (C₀ + 1)) * (‖Hh‖ + 2) + L * C₀) * 8 := by linarith
            have i6 := mul_le_mul_of_nonneg_left i5 hC.le
            linarith
    have hbd2 : ∀ᵐ q ∂cylMeasure, ‖P x q - P y q‖ ≤ G q := by
      have s1 : ((d.1 : Triple 1 4).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] _ := Lp.coeFn_sub (x.1 : Triple 1 4).1 (y.1 : Triple 1 4).1
      have s2 : ((d.2.2 : Triple 1 4).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] _ := Lp.coeFn_sub (x.2.2 : Triple 1 4).1 (y.2.2 : Triple 1 4).1
      have s3 : ((d.1 : Triple 1 4).2.2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] _ := Lp.coeFn_sub (x.1 : Triple 1 4).2.2 (y.1 : Triple 1 4).2.2
      have s4 : ((d.2.2 : Triple 1 4).2.2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] _ := Lp.coeFn_sub (x.2.2 : Triple 1 4).2.2 (y.2.2 : Triple 1 4).2.2
      have hGc : G =ᵐ[cylMeasure] fun q => M₁ * (‖(d.1 : Triple 1 4).1 q‖ + ‖(d.2.2 : Triple 1 4).1 q‖ + ‖(d.1 : Triple 1 4).2.2 q‖ +
          ‖(d.2.2 : Triple 1 4).2.2 q‖) + M₂ * (Real.exp (-(κ * |q.1|)) + ‖(y.1 : Triple 1 4).2.2 q‖ + ‖(y.2.2 : Triple 1 4).2.2 q‖) := by
        filter_upwards [Lp.coeFn_add (M₁ • (u1 + u2 + u3 + u4)) (M₂ • (Hh + u5 + u6)), Lp.coeFn_smul M₁ (u1 + u2 + u3 + u4),
          Lp.coeFn_smul M₂ (Hh + u5 + u6), Lp.coeFn_add (u1 + u2 + u3) u4, Lp.coeFn_add (u1 + u2) u3, Lp.coeFn_add u1 u2,
          Lp.coeFn_add (Hh + u5) u6, Lp.coeFn_add Hh u5, hHc, nT_coe (d.1 : Triple 1 4).1, nT_coe (d.2.2 : Triple 1 4).1,
          nT_coe (d.1 : Triple 1 4).2.2, nT_coe (d.2.2 : Triple 1 4).2.2, nT_coe (y.1 : Triple 1 4).2.2, nT_coe (y.2.2 : Triple 1 4).2.2]
          with q k1 k2 k3 k4 k5 k6 k7 k8 k9 l1 l2 l3 l4 l5 l6
        rw [k1, Pi.add_apply, k2, k3, Pi.smul_apply, Pi.smul_apply, k4, Pi.add_apply, k5, Pi.add_apply, k6, Pi.add_apply,
          k7, Pi.add_apply, k8, Pi.add_apply, k9, l1, l2, l3, l4, l5, l6]
        rfl
      filter_upwards [hae x.1, hae x.2.2, hae y.1, hae y.2.2, hae d.1, hae d.2.2, s1, s2, s3, s4, hGc]
        with q h1 h2 h3 h4 h5 h6 t1 t2 t3 t4 hq
      rw [hq]
      simp only [hP]
      rw [qPoint_sub, qPoint_sub]
      set X := bp χT χN β q x.2.1 (vecToC ((x.1 : Triple 1 4).1 q)) (vecToC ((x.2.2 : Triple 1 4).1 q)) with hX
      set Y := bp χT χN β q y.2.1 (vecToC ((y.1 : Triple 1 4).1 q)) (vecToC ((y.2.2 : Triple 1 4).1 q)) with hY
      set tx := tv χT χN q (vecToC ((x.1 : Triple 1 4).2.2 q)) (vecToC ((x.2.2 : Triple 1 4).2.2 q)) with htx
      set ty := tv χT χN q (vecToC ((y.1 : Triple 1 4).2.2 q)) (vecToC ((y.2.2 : Triple 1 4).2.2 q)) with hty
      have hsplit : wt χT χN q.1 ((J' - J) X tx) - wt χT χN q.1 ((J' - J) Y ty) =
          wt χT χN q.1 ((J' - J) X (tx - ty)) + wt χT χN q.1 (((J' - J) X - (J' - J) Y) ty) := by
        rw [← wt_sub, ← wt_add]; congr 1
        rw [map_sub, ContinuousLinearMap.sub_apply]; abel
      have b1 := h1.trans ((mul_le_mul_of_nonneg_left (hn1 x) hC₀.le).trans e1)
      have b2 := h2.trans ((mul_le_mul_of_nonneg_left (hn3 x) hC₀.le).trans e1)
      have b3 := h3.trans ((mul_le_mul_of_nonneg_left (hn1 y) hC₀.le).trans f1)
      have b4 := h4.trans ((mul_le_mul_of_nonneg_left (hn3 y) hC₀.le).trans f1)
      have hp1 := pA q x.2.1 _ _ ((hn2 x).trans e2) b1 b2 0 ‖(d.1 : Triple 1 4).2.2 q‖ ‖(d.2.2 : Triple 1 4).2.2 q‖ (tx - ty)
        le_rfl (norm_nonneg _) (norm_nonneg _) (by
          have : (tx - ty).1 = (Real.exp (χT q.1) : ℂ) * vecToC ((d.1 : Triple 1 4).2.2 q) := by
            rw [t3, Pi.sub_apply, vecToC_sub]; simp only [htx, hty, tv, Prod.fst_sub]; ring
          rw [this, norm_mul, Complex.norm_real, norm_vecToC, Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, zero_add]) (by
          have : (tx - ty).2 = (Real.exp (χN q.1) : ℂ) * vecToC ((d.2.2 : Triple 1 4).2.2 q) := by
            rw [t4, Pi.sub_apply, vecToC_sub]; simp only [htx, hty, tv, Prod.snd_sub]; ring
          rw [this, norm_mul, Complex.norm_real, norm_vecToC, Real.norm_of_nonneg (Real.exp_pos _).le])
      have hp2 := pB q x.2.1 _ _ y.2.1 _ _ ((hn2 x).trans e2) b1 b2 ((hn2 y).trans f2) b3 b4 (2 * π) ‖(y.1 : Triple 1 4).2.2 q‖
        ‖(y.2.2 : Triple 1 4).2.2 q‖ ty (by positivity) (norm_nonneg _) (norm_nonneg _) (hvt q _ _).1 (hvt q _ _).2
      rw [← vecToC_sub, ← vecToC_sub, ← Pi.sub_apply, ← Pi.sub_apply, ← t1, ← t2, norm_vecToC, norm_vecToC] at hp2
      rw [norm_vecToC] at h5 h6
      rw [hsplit]
      refine (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans ?_)
      have hc : ‖x.2.1 - y.2.1‖ ≤ ‖d‖ := hn2 d
      have i5 : ‖(d.1 : Triple 1 4).1 q‖ ≤ C₀ * ‖d‖ := h5.trans (mul_le_mul_of_nonneg_left (hn1 d) hC₀.le)
      have i6 : ‖(d.2.2 : Triple 1 4).1 q‖ ≤ C₀ * ‖d‖ := h6.trans (mul_le_mul_of_nonneg_left (hn3 d) hC₀.le)
      exact arith C η L C₀ ‖d‖ _ _ _ _ _ _ _ _ _ hL (by positivity) hC₀.le hdn (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (Real.exp_pos _).le hc i5 i6
    simp only [hx, hy, dif_pos]
    refine (max_le ?_ ?_).trans hGn
    · refine Lp.norm_le_norm_of_ae_le ?_
      show ∀ᵐ q ∂cylMeasure, ‖((hm1' x hx).toLp _ - (hm1' y hy).toLp _ : LpCyl 1 4) q‖ ≤ ‖G q‖
      filter_upwards [hbd2, (hm1' x hx).coeFn_toLp, (hm1' y hy).coeFn_toLp, Lp.coeFn_sub ((hm1' x hx).toLp _) ((hm1' y hy).toLp _)]
        with q hq h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2, ← cToVec_sub, norm_cToVec]
      exact (norm_fst_le (P x q - P y q)).trans (hq.trans (le_abs_self _))
    · refine Lp.norm_le_norm_of_ae_le ?_
      show ∀ᵐ q ∂cylMeasure, ‖((hm2' x hx).toLp _ - (hm2' y hy).toLp _ : LpCyl 1 4) q‖ ≤ ‖G q‖
      filter_upwards [hbd2, (hm2' x hx).coeFn_toLp, (hm2' y hy).coeFn_toLp, Lp.coeFn_sub ((hm2' x hx).toLp _) ((hm2' y hy).toLp _)]
        with q hq h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2, ← cToVec_sub, norm_cToVec]
      exact (norm_snd_le (P x q - P y q)).trans (hq.trans (le_abs_self _))
  · intro x hx
    simp only [hx, dif_pos]
    exact ⟨(hm1' x hx).coeFn_toLp, (hm2' x hx).coeFn_toLp⟩

end CJP2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

private theorem solution (ρ lam δ δT : ℝ) (hρ : 0 < ρ) (hlam : lam < δ) (hδ : δ < 0)
    (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ) (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∃ K > 0, ∀ (J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      ContinuousOn J (univ ×ˢ ball (0 : ℂ) ρ) → ContinuousOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ N : QDom → LpCyl 1 4 × LpCyl 1 4, ‖N 0‖ ≤ K * η ∧
        (∀ x ∈ ball (0 : QDom) ε, ∀ y ∈ ball (0 : QDom) ε, ‖N x - N y‖ ≤ K * η * ‖x - y‖) ∧
        ∀ x ∈ ball (0 : QDom) ε,
          (((N x).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).1) ∧
          (((N x).2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).2) :=
  CJP2.op ρ lam δ δT hρ hlam hδ hδT χT χN β hχT hχN hβ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Change of the weighted Cauchy–Riemann expression `qPoint` under a change of the structure `J`. If `J' - J` satisfies, with a
constant `η`, a weighted pointwise bound and a weighted local Lipschitz bound on `ℂ × ball 0 ρ` (the factor in front of the
tangential slot decays like `(1 + ‖z‖) ^ (lam / 2π) + ‖w‖` with `lam < δ`), then `x ↦ qPoint J' x - qPoint J x` is, on a fixed
ball of unknowns, a map to `L⁴ × L⁴` whose value at `0` and whose Lipschitz constant are at most `K * η`. The radius `ε` and
the constant `K` depend only on `ρ` and the weights. -/
theorem exists_lipschitz_qPoint_sub_of_weighted_bound (ρ lam δ δT : ℝ) (hρ : 0 < ρ) (hlam : lam < δ) (hδ : δ < 0)
    (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ) (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∃ K > 0, ∀ (J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      ContinuousOn J (univ ×ˢ ball (0 : ℂ) ρ) → ContinuousOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ N : QDom → LpCyl 1 4 × LpCyl 1 4, ‖N 0‖ ≤ K * η ∧
        (∀ x ∈ ball (0 : QDom) ε, ∀ y ∈ ball (0 : QDom) ε, ‖N x - N y‖ ≤ K * η * ‖x - y‖) ∧
        ∀ x ∈ ball (0 : QDom) ε,
          (((N x).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).1) ∧
          (((N x).2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).2) := by
  first
  | exact _root_.solution ρ lam δ δT hρ hlam hδ hδT χT χN β hχT hχN hβ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
