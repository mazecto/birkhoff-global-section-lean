import Mathlib

section


open Set Real

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOI_int
section
open Set Real MeasureTheory intervalIntegral

private theorem integral_cos_scaled {n L : ℝ} (hn : 0 < n) : ∫ s in (0:ℝ)..L, cos (n * s) = sin (n * L) / n := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hn.ne']
  simp [div_eq_inv_mul]

private theorem integral_cos_pos_part {n L : ℝ} (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) :
    ∫ s in (0:ℝ)..L, max (cos (n * s)) 0 = 1 / n := by
  have hc : Continuous fun s : ℝ => max (cos (n * s)) 0 := by fun_prop
  have hp : n * (π / (2 * n)) = π / 2 := by field_simp
  have h0 : 0 ≤ π / (2 * n) := by positivity
  have hpL : π / (2 * n) ≤ L := by rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / (2 * n))) (hc.intervalIntegrable _ L)]
  have e1 : ∫ s in (0:ℝ)..(π / (2 * n)), max (cos (n * s)) 0 = ∫ s in (0:ℝ)..(π / (2 * n)), cos (n * s) := by
    apply integral_congr
    intro s hs
    rw [uIcc_of_le h0] at hs
    have h3 : n * s ≤ π / 2 := hp ▸ mul_le_mul_of_nonneg_left hs.2 hn.le
    have h4 : 0 ≤ n * s := mul_nonneg hn.le hs.1
    exact max_eq_left (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h3)
  have e2 : ∫ s in (π / (2 * n))..L, max (cos (n * s)) 0 = ∫ s in (π / (2 * n))..L, (0:ℝ) := by
    apply integral_congr
    intro s hs
    rw [uIcc_of_le hpL] at hs
    have h3 : π / 2 ≤ n * s := hp ▸ mul_le_mul_of_nonneg_left hs.1 hn.le
    have h4 : n * s ≤ n * L := mul_le_mul_of_nonneg_left hs.2 hn.le
    exact max_eq_right (cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [pi_pos]))
  rw [e1, e2, integral_cos_scaled hn, hp]
  simp

private theorem integral_cos_neg_part {n L : ℝ} (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) :
    ∫ s in (0:ℝ)..L, max (-cos (n * s)) 0 = (1 - sin (n * L)) / n := by
  have : ∀ s, max (-cos (n * s)) 0 = max (cos (n * s)) 0 - cos (n * s) := fun s => by
    rcases le_total 0 (cos (n * s)) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  simp_rw [this]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_pos_part hn h1 h2, integral_cos_scaled hn]
  ring
namespace MeanSq
variable {L F G : ℝ} {f g : ℝ → ℝ}
end MeanSq

private theorem hasDerivAt_expI (n s : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * n * s))
    (Complex.I * n * Complex.exp (Complex.I * n * s)) s := by
  have h : HasDerivAt (fun s : ℝ => Complex.I * n * (s : ℂ)) (Complex.I * n) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (n : ℂ))
  simpa [mul_comm] using h.cexp

private theorem norm_expI (n s : ℝ) : ‖Complex.exp (Complex.I * n * s)‖ = 1 := by
  rw [show Complex.I * n * s = ((n * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem expI_eq (n s : ℝ) : Complex.exp (Complex.I * n * s) = cos (n * s) + sin (n * s) * Complex.I := by
  rw [show Complex.I * n * s = ((n * s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  push_cast; rfl

end

-- part KOI_ode
section
open Set Real MeasureTheory intervalIntegral

private theorem launch_core {L S n δ q b η I J σ : ℝ} (hL : 0 < L) (hS0 : 0 ≤ S) (hSL : S ≤ L) (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π)
    {P0 P1 : ℝ → ℝ} (c0 : Continuous P0) (c1 : Continuous P1) (p0 : ∀ s, 0 ≤ P0 s) (p1 : ∀ s, 0 ≤ P1 s)
    {y A E : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 S)) (hAc : Continuous A)
    (hd : ∀ s ∈ Ico 0 S, HasDerivWithinAt y (-Complex.I * n * y s + E s) (Ici s) s)
    (hA : ∀ s, ‖A s‖ ≤ b) (hq : 0 ≤ q) (hη : 0 < η) (hδ : 0 < δ) (hσ : |σ| ≤ 1)
    (hE : ∀ s ∈ Ico 0 S, (∀ t ∈ Icc 0 s, ‖y t + A t‖ ≤ δ) →
      ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ q ∧ ‖E s + Q‖ ≤ P0 s + P1 s * |(y s + A s).im|)
    (h0 : y 0 = σ * η * Complex.I) (hsum : b + I + η ≤ δ)
    (hI : ∫ s in (0:ℝ)..L, (q + P0 s + P1 s * δ) < I)
    (hJ : ∫ s in (0:ℝ)..L, (P0 s + P1 s * (b + I + η * |cos (n * s)|)) ≤ J)
    (hs : J + q / n < η * sin (n * L)) :
    (∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ) ∧ (S = L → (σ = 1 ∨ σ = -1) → 0 < σ * (y L).re) := by
  set β : ℝ → ℝ := fun s => q + P0 s + P1 s * δ with hβ
  have cβ : Continuous β := by fun_prop
  have pβ : ∀ s, 0 ≤ β s := fun s => by have := p0 s; have := p1 s; positivity
  set B : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, β s with hB
  have dB : ∀ t, HasDerivAt B (β t) t := fun t => integral_hasDerivAt_right (cβ.intervalIntegrable _ _)
    cβ.aestronglyMeasurable.stronglyMeasurableAtFilter cβ.continuousAt
  have mB : ∀ t ∈ Icc 0 L, B t ≤ B L := fun t ht => by
    have := integral_add_adjacent_intervals (cβ.intervalIntegrable (μ := volume) 0 t) (cβ.intervalIntegrable t L)
    have h3 : 0 ≤ ∫ s in t..L, β s := integral_nonneg ht.2 fun s _ => pβ s
    simp only [hB]; linarith
  -- comparison with the rotation
  have key : ∀ s₁ ∈ Icc 0 S, (∀ t ∈ Icc 0 s₁, ‖y t + A t‖ ≤ δ) →
      ∀ t ∈ Icc 0 s₁, ‖Complex.exp (Complex.I * n * t) * y t - σ * η * Complex.I‖ < I := by
    intro s₁ hs₁ hb t ht
    have hsub : Icc 0 s₁ ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs₁.2
    refine lt_of_le_of_lt ?_ ((mB t ⟨ht.1, ht.2.trans (hs₁.2.trans hSL)⟩).trans_lt hI)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := s₁)
      (f := fun t : ℝ => Complex.exp (Complex.I * n * t) * y t - σ * η * Complex.I)
      (f' := fun t : ℝ => Complex.exp (Complex.I * n * t) * E t) (B := B) (B' := β) ?_ ?_ ?_ ?_ ?_ ?_ ht
    · exact ((Continuous.continuousOn (by fun_prop)).mul (hy.mono hsub)).sub continuousOn_const
    · intro s hs
      have := (((hasDerivAt_expI n s).hasDerivWithinAt (s := Ici s)).mul
        (hd s ⟨hs.1, hs.2.trans_le hs₁.2⟩)).sub_const (σ * η * Complex.I)
      exact this.congr_deriv (by ring)
    · simp [h0, hB]
    · exact fun s _ => (dB s).continuousAt.continuousWithinAt
    · exact fun s _ => (dB s).hasDerivWithinAt
    · intro s hs
      obtain ⟨Q, hQ0, hQ, hQE⟩ := hE s ⟨hs.1, hs.2.trans_le hs₁.2⟩ fun t ht => hb t ⟨ht.1, ht.2.trans hs.2.le⟩
      rw [norm_mul, norm_expI, one_mul]
      have e1 : ‖E s‖ ≤ ‖E s + Q‖ + Q := by
        have := norm_sub_le (E s + Q) (Q : ℂ)
        simpa [abs_of_nonneg hQ0] using this
      have e2 : |(y s + A s).im| ≤ δ := (Complex.abs_im_le_norm _).trans (hb s ⟨hs.1, hs.2.le⟩)
      have e3 := mul_le_mul_of_nonneg_left e2 (p1 s)
      simp only [hβ]; linarith
  have back : ∀ t, y t = Complex.exp (Complex.I * (-n : ℝ) * t) * (Complex.exp (Complex.I * n * t) * y t) := fun t => by
    rw [← mul_assoc, ← Complex.exp_add]
    have : Complex.I * ((-n : ℝ) : ℂ) * t + Complex.I * n * t = 0 := by push_cast; ring
    rw [this]; simp
  have hση : ‖(σ * η * Complex.I : ℂ)‖ ≤ η := by
    have : ‖(σ * η * Complex.I : ℂ)‖ = |σ| * η := by simp [abs_of_pos hη]
    rw [this]; exact mul_le_of_le_one_left hη.le hσ
  have step : ∀ s₁ ∈ Icc 0 S, (∀ t ∈ Icc 0 s₁, ‖y t + A t‖ ≤ δ) → ∀ t ∈ Icc 0 s₁, ‖y t + A t‖ < δ := by
    intro s₁ hs₁ hb t ht
    have h3 := key s₁ hs₁ hb t ht
    have h4 : ‖y t‖ = ‖Complex.exp (Complex.I * n * t) * y t‖ := by rw [norm_mul, norm_expI, one_mul]
    have h5 := hση
    have h6 := norm_add_le (Complex.exp (Complex.I * n * t) * y t - σ * η * Complex.I) (σ * η * Complex.I)
    rw [sub_add_cancel] at h6
    linarith [norm_add_le (y t) (A t), hA t]
  have hIpos : 0 < I := lt_of_le_of_lt (integral_nonneg hL.le fun s _ => pβ s) hI
  have all : ∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₂, hs₂, hs₂'⟩ := hcon
    have cN : ContinuousOn (fun s => ‖y s + A s‖) (Icc 0 S) := (hy.add hAc.continuousOn).norm
    have hK : IsCompact (Icc 0 S ∩ (fun s => ‖y s + A s‖) ⁻¹' Ici δ) :=
      isCompact_Icc.of_isClosed_subset (cN.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨m, hm, hmin⟩ := hK.exists_isLeast ⟨s₂, hs₂, hs₂'.le⟩
    have hlt : ∀ t ∈ Ico 0 m, ‖y t + A t‖ < δ := fun t ht => by
      by_contra h
      exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, not_lt.1 h⟩) (not_le.2 ht.2)
    have hm0 : 0 < m := by
      rcases hm.1.1.eq_or_lt with h | h
      · exfalso
        have h3 : δ ≤ ‖y m + A m‖ := hm.2
        rw [← h, h0] at h3
        have h5 := hση
        linarith [norm_add_le (σ * η * Complex.I : ℂ) (A 0), hA 0]
      · exact h
    have hle : ∀ t ∈ Icc 0 m, ‖y t + A t‖ ≤ δ := by
      have hcl : closure (Ico 0 m) = Icc 0 m := closure_Ico hm0.ne
      intro t ht
      have h3 : ContinuousOn (fun s => ‖y s + A s‖) (closure (Ico 0 m)) := hcl ▸ cN.mono (Icc_subset_Icc le_rfl hm.1.2)
      exact le_on_closure (fun s hs => (hlt s hs).le) h3 continuousOn_const (hcl ▸ ht)
    exact absurd (step m hm.1 hle m ⟨hm0.le, le_rfl⟩) (not_lt.2 hm.2)
  refine ⟨all, fun hSe hσ1 => ?_⟩
  have hLS := hSe.symm
  subst hLS
  have hσ2 : |σ| = 1 := by rcases hσ1 with rfl | rfl <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have him : ∀ t ∈ Icc 0 L, |(y t + A t).im| ≤ b + I + η * |cos (n * t)| := by
    intro t ht
    have h3 := key L ⟨hL.le, le_rfl⟩ all t ht
    set g := Complex.exp (Complex.I * n * t) * y t - σ * η * Complex.I with hg
    have h4 : y t = Complex.exp (Complex.I * (-n : ℝ) * t) * g + σ * η * (Complex.I * Complex.exp (Complex.I * (-n : ℝ) * t)) := by
      rw [hg, mul_sub, ← back t]; ring
    have h5 : (Complex.I * Complex.exp (Complex.I * (-n : ℝ) * t)).im = cos (n * t) := by
      rw [expI_eq]; simp [Complex.cos_ofReal_re]
      simp [← Complex.ofReal_mul, Complex.cos_ofReal_re]
    have h6 : (y t).im = (Complex.exp (Complex.I * (-n : ℝ) * t) * g).im + σ * η * cos (n * t) := by
      rw [h4, Complex.add_im, ← Complex.ofReal_mul, Complex.im_ofReal_mul, h5]
    have h7 : |(Complex.exp (Complex.I * (-n : ℝ) * t) * g).im| ≤ I := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_expI, one_mul]; exact h3.le
    have h8 : |σ * η * cos (n * t)| = η * |cos (n * t)| := by rw [abs_mul, abs_mul, hσ2, abs_of_pos hη, one_mul]
    rw [Complex.add_im, h6]
    have h9 := (Complex.abs_im_le_norm (A t)).trans (hA t)
    have := abs_add_le ((Complex.exp (Complex.I * (-n : ℝ) * t) * g).im + σ * η * cos (n * t)) (A t).im
    have := abs_add_le ((Complex.exp (Complex.I * (-n : ℝ) * t) * g).im) (σ * η * cos (n * t))
    linarith
  -- the real part at the end
  set γ : ℝ → ℝ := fun s => P0 s + P1 s * (b + I + η * |cos (n * s)|) + q * max (σ * cos (n * (L - s))) 0 with hγ
  have cγ : Continuous γ := by fun_prop
  have dγ : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, γ s) (γ t) t := fun t =>
    integral_hasDerivAt_right (cγ.intervalIntegrable _ _) cγ.aestronglyMeasurable.stronglyMeasurableAtFilter cγ.continuousAt
  have hmax : ∫ s in (0:ℝ)..L, max (σ * cos (n * (L - s))) 0 ≤ 1 / n := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => max (σ * cos (n * s)) 0) L]
    simp only [sub_self, sub_zero]
    rcases hσ1 with rfl | rfl
    · simp only [one_mul]; exact (integral_cos_pos_part hn h1 h2).le
    · simp only [neg_one_mul]
      rw [integral_cos_neg_part hn h1 h2]
      have : 0 ≤ sin (n * L) := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) h2
      gcongr; linarith
  have hΓ : ∫ s in (0:ℝ)..L, γ s < η * sin (n * L) := by
    simp only [hγ]
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul]
    have := mul_le_mul_of_nonneg_left hmax hq
    have e : q * (1 / n) = q / n := by ring
    linarith
  set f : ℝ → ℝ := fun s => -(σ * (Complex.exp (Complex.I * n * (s - L : ℝ)) * y s).re) with hf
  have dexp : ∀ s, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * n * (s - L : ℝ)))
      (Complex.I * n * Complex.exp (Complex.I * n * (s - L : ℝ))) s := fun s => by
    simpa using (hasDerivAt_expI n (s - L)).comp_sub_const s L
  have hfin := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := L) (f := f)
    (f' := fun s => -(σ * (Complex.exp (Complex.I * n * (s - L : ℝ)) * E s).re))
    (B := fun t => f 0 + ∫ s in (0:ℝ)..t, γ s) (B' := γ) ?_ ?_ (by simp) ?_ ?_ ?_ (right_mem_Icc.2 hL.le)
  · have e0 : f 0 = -(η * sin (n * L)) := by
      simp only [hf, h0]
      rw [expI_eq]
      have : n * (0 - L) = -(n * L) := by ring
      rw [this, cos_neg, sin_neg]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring_nf
      rw [show σ ^ 2 = 1 by rw [sq, hσσ]]; ring
    have eL : f L = -(σ * (y L).re) := by simp [hf]
    rw [eL, e0] at hfin
    linarith
  · refine ContinuousOn.neg (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_))
    exact (Continuous.continuousOn (by fun_prop)).mul hy
  · intro s hs
    have h3 := ((dexp s).hasDerivWithinAt (s := Ici s)).mul (hd s hs)
    have h4 := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s h3).const_mul σ |>.neg
    refine h4.congr_deriv ?_
    rw [Complex.reCLM_apply]
    congr 3
    ring
  · exact fun s _ => ((dγ s).continuousAt.continuousWithinAt).const_add _
  · exact fun s _ => ((dγ s).hasDerivWithinAt).const_add _
  · intro s hs
    have hsI : s ∈ Icc 0 L := ⟨hs.1, hs.2.le⟩
    obtain ⟨Q, hQ0, hQ, hQE⟩ := hE s hs fun t ht => all t ⟨ht.1, ht.2.trans hs.2.le⟩
    have e1 : (Complex.exp (Complex.I * n * (s - L : ℝ)) * E s).re
        = (Complex.exp (Complex.I * n * (s - L : ℝ)) * (E s + Q)).re - cos (n * (L - s)) * Q := by
      rw [mul_add, Complex.add_re, Complex.re_mul_ofReal, expI_eq]
      have : n * (s - L) = -(n * (L - s)) := by ring
      rw [this, cos_neg]
      simp [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.cos_ofReal_re, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have e2 : |(Complex.exp (Complex.I * n * (s - L : ℝ)) * (E s + Q)).re| ≤ P0 s + P1 s * |(y s + A s).im| := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_expI, one_mul]; exact hQE
    have e3 := mul_le_mul_of_nonneg_left (him s hsI) (p1 s)
    have e4 : σ * cos (n * (L - s)) * Q ≤ q * max (σ * cos (n * (L - s))) 0 := by
      calc _ ≤ max (σ * cos (n * (L - s))) 0 * Q := mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0
        _ ≤ max (σ * cos (n * (L - s))) 0 * q := mul_le_mul_of_nonneg_left hQ (le_max_right _ _)
        _ = _ := mul_comm _ _
    have e5 : |σ * (Complex.exp (Complex.I * n * (s - L : ℝ)) * (E s + Q)).re| ≤ P0 s + P1 s * |(y s + A s).im| := by
      rw [abs_mul, hσ2, one_mul]; exact e2
    have := neg_abs_le (σ * (Complex.exp (Complex.I * n * (s - L : ℝ)) * (E s + Q)).re)
    simp only [hγ]
    rw [e1, mul_sub, ← mul_assoc]
    linarith

end

end BirkhoffGlobalSection.LaunchBound

namespace CurveTheory
end CurveTheory

open CurveTheory

private theorem solution {L S n δ q b η I J σ : ℝ} (hL : 0 < L) (hS0 : 0 ≤ S) (hSL : S ≤ L) (hn : 0 < n)
    (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) {P0 P1 : ℝ → ℝ} (c0 : Continuous P0) (c1 : Continuous P1) (p0 : ∀ s, 0 ≤ P0 s) (p1 : ∀ s, 0 ≤ P1 s)
    {y A E : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 S)) (hAc : Continuous A)
    (hd : ∀ s ∈ Ico 0 S, HasDerivWithinAt y (-Complex.I * n * y s + E s) (Ici s) s)
    (hA : ∀ s, ‖A s‖ ≤ b) (hq : 0 ≤ q) (hη : 0 < η) (hδ : 0 < δ) (hσ : |σ| ≤ 1)
    (hE : ∀ s ∈ Ico 0 S, (∀ t ∈ Icc 0 s, ‖y t + A t‖ ≤ δ) →
      ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ q ∧ ‖E s + Q‖ ≤ P0 s + P1 s * |(y s + A s).im|)
    (h0 : y 0 = σ * η * Complex.I) (hsum : b + I + η ≤ δ)
    (hI : ∫ s in (0:ℝ)..L, (q + P0 s + P1 s * δ) < I)
    (hJ : ∫ s in (0:ℝ)..L, (P0 s + P1 s * (b + I + η * |cos (n * s)|)) ≤ J)
    (hs : J + q / n < η * sin (n * L)) :
    (∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ) ∧ (S = L → (σ = 1 ∨ σ = -1) → 0 < σ * (y L).re) :=
  BirkhoffGlobalSection.LaunchBound.launch_core hL hS0 hSL hn h1 h2 c0 c1 p0 p1 hy hAc hd hA hq hη hδ hσ hE h0 hsum hI hJ hs

end

open Set Real

namespace CurveTheory

/-- A solution of `y' = -i n y + E` on `[0, S]`, `S ≤ L`, where `E` is, up to a nonpositive real part `-Q` with `Q ≤ q`, bounded by
`P₀ + P₁ |Im (y + A)|` as long as `|y + A| ≤ δ`. Under integral bounds on `P₀`, `P₁` the solution keeps `|y + A| ≤ δ`, and if it starts at `± i η`
and `S = L`, then the sign of `Re y(L)` is the sign of the start. -/
theorem perturbed_rotation_confinement {L S n δ q b η I J σ : ℝ} (hL : 0 < L) (hS0 : 0 ≤ S) (hSL : S ≤ L) (hn : 0 < n)
    (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) {P0 P1 : ℝ → ℝ} (c0 : Continuous P0) (c1 : Continuous P1) (p0 : ∀ s, 0 ≤ P0 s) (p1 : ∀ s, 0 ≤ P1 s)
    {y A E : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 S)) (hAc : Continuous A)
    (hd : ∀ s ∈ Ico 0 S, HasDerivWithinAt y (-Complex.I * n * y s + E s) (Ici s) s)
    (hA : ∀ s, ‖A s‖ ≤ b) (hq : 0 ≤ q) (hη : 0 < η) (hδ : 0 < δ) (hσ : |σ| ≤ 1)
    (hE : ∀ s ∈ Ico 0 S, (∀ t ∈ Icc 0 s, ‖y t + A t‖ ≤ δ) →
      ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ q ∧ ‖E s + Q‖ ≤ P0 s + P1 s * |(y s + A s).im|)
    (h0 : y 0 = σ * η * Complex.I) (hsum : b + I + η ≤ δ)
    (hI : ∫ s in (0:ℝ)..L, (q + P0 s + P1 s * δ) < I)
    (hJ : ∫ s in (0:ℝ)..L, (P0 s + P1 s * (b + I + η * |cos (n * s)|)) ≤ J)
    (hs : J + q / n < η * sin (n * L)) :
    (∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ) ∧ (S = L → (σ = 1 ∨ σ = -1) → 0 < σ * (y L).re) := by
  first
  | exact _root_.solution hL hS0 hSL hn h1 h2 c0 c1 p0 p1 hy hAc hd hA hq hη hδ hσ hE h0 hsum hI hJ hs
  | (apply _root_.solution <;> assumption)

end CurveTheory
