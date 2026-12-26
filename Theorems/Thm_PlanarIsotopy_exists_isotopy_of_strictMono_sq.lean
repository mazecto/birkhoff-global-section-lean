import Mathlib

section


open Set
open scoped ContDiff
open Set Filter Topology Complex

namespace PlanarIsotopy

namespace Aux

/-- Reduction of the real line to a half period. -/
private theorem reduce (L : ℝ) (hL : 0 < L) (t : ℝ) :
    ∃ a ∈ Icc (0 : ℝ) L, ∃ n : ℤ, t = a + 2 * L * n ∨ t = -a + 2 * L * n := by
  have h2 : 0 < 2 * L := by linarith
  obtain ⟨n, hn, -⟩ := existsUnique_zsmul_near_of_pos h2 t
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at hn
  by_cases h : t - 2 * L * n ≤ L
  · exact ⟨t - 2 * L * n, ⟨by nlinarith [hn.1], h⟩, n, Or.inl (by ring)⟩
  · push Not at h
    exact ⟨2 * L * (n + 1) - t, ⟨by nlinarith [hn.2], by nlinarith⟩, n + 1,
      Or.inr (by push_cast; ring)⟩

private theorem conj_re_im {z w : ℂ} (h : z = (starRingEnd ℂ) w) : z.re = w.re ∧ z.im = -w.im := by
  subst h; exact ⟨Complex.conj_re w, Complex.conj_im w⟩

section

variable (L : ℝ) (Q : ℝ → ℂ)

/-- A closed curve that is symmetric about the real axis, whose lower half is a strict graph. -/
private structure SymCurve : Prop where
  per : ∀ t, Q (t + 2 * L) = Q t
  refl : ∀ t, Q (-t) = (starRingEnd ℂ) (Q t)
  mono : StrictMonoOn (fun t => (Q t).re) (Icc 0 L)
  low : ∀ t ∈ Ioo 0 L, (Q t).im < 0

variable {L Q}

private theorem SymCurve.perZ (h : SymCurve L Q) (t : ℝ) (n : ℤ) : Q (t + 2 * L * n) = Q t := by
  have h2 : Function.Periodic Q (2 * L) := h.per
  have := h2.int_mul n t
  rwa [mul_comm (n : ℝ)] at this

private theorem SymCurve.inj (hL : 0 < L) (h : SymCurve L Q) {t t' : ℝ} (he : Q t = Q t') :
    ∃ k : ℤ, t = t' + 2 * L * k := by
  obtain ⟨a, ha, n, hn⟩ := reduce L hL t
  obtain ⟨b, hb, m, hm⟩ := reduce L hL t'
  have hva : (Q t = Q a ∧ t = a + 2 * L * n) ∨ (Q t = (starRingEnd ℂ) (Q a) ∧ t = -a + 2 * L * n) := by
    rcases hn with hn | hn
    · exact Or.inl ⟨by rw [hn, h.perZ], hn⟩
    · exact Or.inr ⟨by rw [hn, h.perZ, h.refl], hn⟩
  have hvb : (Q t' = Q b ∧ t' = b + 2 * L * m) ∨
      (Q t' = (starRingEnd ℂ) (Q b) ∧ t' = -b + 2 * L * m) := by
    rcases hm with hm | hm
    · exact Or.inl ⟨by rw [hm, h.perZ], hm⟩
    · exact Or.inr ⟨by rw [hm, h.perZ, h.refl], hm⟩
  have hra : (Q t).re = (Q a).re := by
    rcases hva with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]; exact Complex.conj_re _
  have hrb : (Q t').re = (Q b).re := by
    rcases hvb with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]; exact Complex.conj_re _
  have hab : a = b := h.mono.injOn ha hb (by show (Q a).re = (Q b).re; rw [← hra, ← hrb, he])
  subst hab
  have hopp : Q a = (starRingEnd ℂ) (Q a) → a = 0 ∨ a = L := by
    intro h1
    by_contra hcon
    push Not at hcon
    have h2 := h.low a ⟨lt_of_le_of_ne ha.1 (Ne.symm hcon.1), lt_of_le_of_ne ha.2 hcon.2⟩
    have h3 := (conj_re_im h1).2
    linarith
  rcases hva with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hvb with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · exact ⟨n - m, by rw [e1, e2]; push_cast; ring⟩
  · rcases hopp (h1.symm.trans (he.trans h2)) with h3 | h3
    · exact ⟨n - m, by rw [e1, e2, h3]; push_cast; ring⟩
    · exact ⟨n - m + 1, by rw [e1, e2, h3]; push_cast; ring⟩
  · rcases hopp (h2.symm.trans (he.symm.trans h1)) with h3 | h3
    · exact ⟨n - m, by rw [e1, e2, h3]; push_cast; ring⟩
    · exact ⟨n - m - 1, by rw [e1, e2, h3]; push_cast; ring⟩
  · exact ⟨n - m, by rw [e1, e2]; push_cast; ring⟩

/-- The derivative does not vanish if it does not vanish on the half period. -/
private theorem SymCurve.deriv_ne (hL : 0 < L) (h : SymCurve L Q) (Q' : ℝ → ℂ)
    (hd : ∀ t, HasDerivAt Q (Q' t) t) (h0 : ∀ a ∈ Icc 0 L, Q' a ≠ 0) (t : ℝ) : Q' t ≠ 0 := by
  obtain ⟨a, ha, n, hn⟩ := reduce L hL t
  intro hz
  apply h0 a ha
  rcases hn with hn | hn
  · have h1 : HasDerivAt (fun s => Q (s + 2 * L * n)) (Q' t) a := by
      have := hd t; rw [hn] at this ⊢; exact this.comp_add_const a _
    have h2 : (fun s => Q (s + 2 * L * n)) = Q := funext fun s => h.perZ s n
    rw [h2] at h1
    rw [(hd a).unique h1, hz]
  · have h1 : HasDerivAt (fun s => Q (2 * L * n - s)) (-Q' t) a := by
      have e : t = 2 * L * n - a := by rw [hn]; ring
      have := hd t; rw [e] at this ⊢; exact this.comp_const_sub _ a
    have h2 : (fun s => Q (2 * L * n - s)) = fun s => (starRingEnd ℂ) (Q s) := funext fun s => by
      rw [show 2 * L * n - s = -s + 2 * L * n by ring, h.perZ, h.refl]
    rw [h2, hz, neg_zero] at h1
    have h3 : HasDerivAt (fun s => (starRingEnd ℂ) (Q s)) ((starRingEnd ℂ) (Q' a)) a :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a (hd a)
    have := h3.unique h1
    simpa using this

end

end Aux

open Aux

/-- A symmetric antipodal curve whose square is a graph over the axis is isotopic to a round circle. -/
private theorem exists_isotopy_of_strictMono_sq_aux (L : ℝ) (hL : 0 < L) (Z : ℝ → ℂ) (hZ : ContDiff ℝ ∞ Z)
    (hanti : ∀ t, Z (t + 2 * L) = -Z t) (hrefl : ∀ t, Z (-t) = -(starRingEnd ℂ) (Z t))
    (h0 : ∀ t, Z t ≠ 0) (himm : ∀ t, deriv Z t ≠ 0)
    (hmono : StrictMonoOn (fun t => (Z t ^ 2).re) (Icc 0 L))
    (hlow : ∀ t ∈ Ioo 0 L, (Z t ^ 2).im < 0) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧ (∀ lam t, F (lam, t + 2 * L) = -F (lam, t)) ∧
      (∀ lam t, F (lam, t) ≠ 0) ∧
      (∀ lam t t', F (lam, t) = F (lam, t') → ∃ n : ℤ, t = t' + 4 * L * n) ∧
      (∀ lam t, deriv (fun t => F (lam, t)) t ≠ 0) ∧ (∀ t, F (0, t) = Z t) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ t : ℝ, F (1, t) = u * Complex.exp ((Real.pi * t / (2 * L) : ℝ) * I) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ0 : ∀ l, 0 ≤ σ l := Real.smoothTransition.nonneg
  have hσ1 : ∀ l, σ l ≤ 1 := Real.smoothTransition.le_one
  let C : ℝ → ℂ := fun t => -Complex.exp ((Real.pi * t / L : ℝ) * I)
  have hCre : ∀ t, (C t).re = -Real.cos (Real.pi * t / L) := fun t => by
    simp only [C, Complex.neg_re, Complex.exp_ofReal_mul_I_re]
  have hCim : ∀ t, (C t).im = -Real.sin (Real.pi * t / L) := fun t => by
    simp only [C, Complex.neg_im, Complex.exp_ofReal_mul_I_im]
  have hCs : ContDiff ℝ ∞ C := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => ((Real.pi * t / L : ℝ) : ℂ) * I :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).div_const L)).mul contDiff_const
    exact h1.cexp.neg
  have hpiL : 0 < Real.pi / L := by positivity
  have hCd : ∀ t, HasDerivAt C (((Real.pi / L : ℝ) : ℂ) * I * C t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / L) (Real.pi / L) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const L
    refine ((h1.ofReal_comp.mul_const I).cexp.neg).congr_deriv ?_
    simp only [C]; ring
  have hCper : ∀ t, C (t + 2 * L) = C t := by
    intro t
    simp only [C]
    rw [show Real.pi * (t + 2 * L) / L = Real.pi * t / L + 2 * Real.pi by field_simp]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring, Complex.exp_two_pi_mul_I,
      mul_one]
  have hCrefl : ∀ t, C (-t) = (starRingEnd ℂ) (C t) := by
    intro t
    apply Complex.ext
    · rw [Complex.conj_re, hCre, hCre, show Real.pi * -t / L = -(Real.pi * t / L) by ring, Real.cos_neg]
    · rw [Complex.conj_im, hCim, hCim, show Real.pi * -t / L = -(Real.pi * t / L) by ring, Real.sin_neg]
  have hang : ∀ t ∈ Icc (0 : ℝ) L, Real.pi * t / L ∈ Icc 0 Real.pi := fun t ht =>
    ⟨by have := ht.1; positivity, by
      rw [div_le_iff₀ hL]; exact mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le⟩
  have hangO : ∀ t ∈ Ioo (0 : ℝ) L, Real.pi * t / L ∈ Ioo 0 Real.pi := fun t ht =>
    ⟨by have := ht.1; positivity, by
      rw [div_lt_iff₀ hL]; exact mul_lt_mul_of_pos_left ht.2 Real.pi_pos⟩
  have hCmono : StrictMonoOn (fun t => (C t).re) (Icc 0 L) := by
    intro a ha b hb hab
    simp only [hCre]
    have := Real.strictAntiOn_cos (hang a ha) (hang b hb)
      (by rw [div_lt_div_iff_of_pos_right hL]; exact mul_lt_mul_of_pos_left hab Real.pi_pos)
    linarith
  have hClow : ∀ t ∈ Ioo (0 : ℝ) L, (C t).im < 0 := fun t ht => by
    rw [hCim]; linarith [Real.sin_pos_of_mem_Ioo (hangO t ht)]
  -- end points
  have hZ0 : (Z 0).re = 0 := by
    have := congrArg Complex.re (hrefl 0)
    simp at this; linarith
  have hZL : (Z L).im = 0 := by
    have h1 := hanti (-L)
    rw [show -L + 2 * L = L by ring, hrefl, neg_neg] at h1
    have := congrArg Complex.im h1
    simp at this; linarith
  have hsq0 : (Z 0 ^ 2).im = 0 ∧ (Z 0 ^ 2).re < 0 := by
    have hi : (Z 0).im ≠ 0 := fun h => h0 0 (Complex.ext hZ0 h)
    constructor
    · rw [sq, Complex.mul_im, hZ0]; ring
    · rw [sq, Complex.mul_re, hZ0]
      have := mul_self_pos.2 hi; linarith
  have hsqL : (Z L ^ 2).im = 0 ∧ 0 < (Z L ^ 2).re := by
    have hi : (Z L).re ≠ 0 := fun h => h0 L (Complex.ext h hZL)
    constructor
    · rw [sq, Complex.mul_im, hZL]; ring
    · rw [sq, Complex.mul_re, hZL]
      have := mul_self_pos.2 hi; linarith
  have hC0 : C 0 = -1 := by simp [C]
  have hCL : C L = 1 := by
    simp only [C]; rw [mul_div_assoc, div_self hL.ne', mul_one, Complex.exp_pi_mul_I, neg_neg]
  have hZper2 : ∀ t, Z (t + 2 * L) ^ 2 = Z t ^ 2 := fun t => by rw [hanti, neg_sq]
  have hZrefl2 : ∀ t, Z (-t) ^ 2 = (starRingEnd ℂ) (Z t ^ 2) := fun t => by
    rw [hrefl, neg_sq, map_pow]
  -- the quotient stays in the slit plane
  let g : ℝ → ℂ := fun t => C t / Z t ^ 2
  have hgper : ∀ t, g (t + 2 * L) = g t := fun t => by simp only [g, hCper, hZper2]
  have hgrefl : ∀ t, g (-t) = (starRingEnd ℂ) (g t) := fun t => by
    simp only [g, hCrefl, hZrefl2, map_div₀]
  have hgs : ∀ t ∈ Icc (0 : ℝ) L, (g t).im = 0 → 0 < (g t).re := by
    intro t ht hi
    by_contra hneg
    push Not at hneg
    have hZt : Z t ^ 2 ≠ 0 := pow_ne_zero 2 (h0 t)
    have h1 : C t = ((g t).re : ℂ) * Z t ^ 2 := by
      have h2 : g t = ((g t).re : ℂ) := Complex.ext (by simp) (by simpa using hi)
      rw [← h2]; exact (div_mul_cancel₀ _ hZt).symm
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    rw [Complex.re_ofReal_mul] at hre
    rw [Complex.im_ofReal_mul] at him
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hC0] at hre
      rw [← h] at hneg
      simp only [Complex.neg_re, Complex.one_re] at hre
      nlinarith [hsq0.2]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hCL] at hre
      rw [h'] at hneg
      simp only [Complex.one_re] at hre
      nlinarith [hsqL.2]
    · nlinarith [hClow t ⟨h, h'⟩, hlow t ⟨h, h'⟩]
  have hgsl : ∀ t, (g t).im = 0 → 0 < (g t).re := by
    intro t
    have hg2 : Function.Periodic g (2 * L) := hgper
    obtain ⟨a, ha, n, hn⟩ := reduce L hL t
    have hz : ∀ s, g (s + 2 * L * n) = g s := fun s => by
      have := hg2.int_mul n s; rwa [mul_comm (n : ℝ)] at this
    rcases hn with hn | hn
    · rw [hn, hz]; exact hgs a ha
    · rw [hn, hz, hgrefl, Complex.conj_re, Complex.conj_im, neg_eq_zero]; exact hgs a ha
  let W : ℝ × ℝ → ℂ := fun p => (1 - (σ p.1 : ℂ)) + (σ p.1 : ℂ) * g p.2
  have hWsl : ∀ p, W p ∈ Complex.slitPlane := by
    intro p
    have hre : (W p).re = 1 - σ p.1 + σ p.1 * (g p.2).re := by simp [W]
    have him : (W p).im = σ p.1 * (g p.2).im := by simp [W]
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : (W p).im = 0
    · left
      rw [him] at hi
      rw [hre]
      rcases mul_eq_zero.1 hi with h | h
      · rw [h]; norm_num
      · have h1 := hgsl _ h
        have h2 := hσ0 p.1
        have h3 := hσ1 p.1
        rcases eq_or_lt_of_le h3 with h4 | h4
        · rw [h4]; linarith
        · nlinarith [mul_nonneg h2 h1.le]
    · exact Or.inr hi
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hWs : ContDiff ℝ ∞ W := by
    have h1 : ContDiff ℝ ∞ g := by
      have h2 := hCs.mul ((hZ.pow 2).inv fun t => pow_ne_zero 2 (h0 t))
      have e : g = fun x => C x * (Z x ^ 2)⁻¹ := funext fun t => div_eq_mul_inv _ _
      rw [e]; exact h2
    exact (contDiff_const.sub hσs).add (hσs.mul (h1.comp contDiff_snd))
  let F : ℝ × ℝ → ℂ := fun p => Z p.2 * Complex.exp (Complex.log (W p) / 2)
  have hFs : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ fun p => Complex.log (W p) := contDiff_iff_contDiffAt.2 fun p =>
      ContDiffAt.comp p (g := Complex.log) (f := W)
        ((Complex.contDiffAt_log (hWsl p)).restrict_scalars ℝ) hWs.contDiffAt
    exact (hZ.comp contDiff_snd).mul (h1.div_const 2).cexp
  have hFsq : ∀ l t, F (l, t) ^ 2 = (1 - (σ l : ℂ)) * Z t ^ 2 + (σ l : ℂ) * C t := by
    intro l t
    have h1 : Complex.exp (Complex.log (W (l, t)) / 2) ^ 2 = W (l, t) := by
      rw [← Complex.exp_nat_mul]
      rw [show ((2 : ℕ) : ℂ) * (Complex.log (W (l, t)) / 2) = Complex.log (W (l, t)) by
        push_cast; ring]
      exact Complex.exp_log (Complex.slitPlane_ne_zero (hWsl _))
    simp only [F]
    rw [mul_pow, h1]
    have e : Z t ^ 2 * (C t / Z t ^ 2) = C t := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (h0 t))
    simp only [W, g]
    linear_combination (σ l : ℂ) * e
  have hF0 : ∀ l t, F (l, t) ≠ 0 := fun l t => mul_ne_zero (h0 t) (Complex.exp_ne_zero _)
  have hFa : ∀ l t, F (l, t + 2 * L) = -F (l, t) := by
    intro l t
    simp only [F, W, hanti, hgper]; ring
  -- the squared curves
  have hsym : ∀ l, SymCurve L fun t => F (l, t) ^ 2 := by
    intro l
    refine ⟨fun t => by simp only [hFa, neg_sq], fun t => ?_, ?_, ?_⟩
    · simp only [hFsq, hZrefl2, hCrefl, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal]
    · intro a ha b hb hab
      have h1 := hmono ha hb hab
      have h2 := hCmono ha hb hab
      simp only at h1 h2
      have e : ∀ t, (F (l, t) ^ 2).re = (1 - σ l) * (Z t ^ 2).re + σ l * (C t).re := fun t => by
        rw [hFsq, show (1 - (σ l : ℂ)) = ((1 - σ l : ℝ) : ℂ) by push_cast; ring, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      simp only [e]
      rcases eq_or_lt_of_le (hσ1 l) with h4 | h4
      · rw [h4]; linarith
      · nlinarith [hσ0 l, mul_pos (sub_pos.2 h4) (sub_pos.2 h1),
          mul_nonneg (hσ0 l) (sub_pos.2 h2).le]
    · intro t ht
      have h1 := hlow t ht
      have h2 := hClow t ht
      have e : (F (l, t) ^ 2).im = (1 - σ l) * (Z t ^ 2).im + σ l * (C t).im := by
        rw [hFsq, show (1 - (σ l : ℂ)) = ((1 - σ l : ℝ) : ℂ) by push_cast; ring, Complex.add_im,
          Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp only [e]
      rcases eq_or_lt_of_le (hσ1 l) with h4 | h4
      · rw [h4]; linarith
      · nlinarith [hσ0 l, mul_pos (sub_pos.2 h4) (neg_pos.2 h1),
          mul_nonneg (hσ0 l) (neg_pos.2 h2).le]
  have hσ00 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ11 : σ 1 = 1 := Real.smoothTransition.one
  have hFZ : ∀ l, σ l = 0 → ∀ t, F (l, t) = Z t := by
    intro l hl t
    simp only [F, W, hl]; simp
  refine ⟨F, hFs, hFa, hF0, ?_, ?_, hFZ 0 hσ00, ?_⟩
  · intro l t t' he
    obtain ⟨k, hk⟩ := (hsym l).inj hL (t := t) (t' := t') (by simp only [he])
    have ha : Function.Antiperiodic (fun t => F (l, t)) (2 * L) := hFa l
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, by rw [hk, hm]; push_cast; ring⟩
    · exfalso
      have h1 : t = (t' + 2 * L) + 2 * L * ((2 * m : ℤ) : ℝ) := by rw [hk, hm]; push_cast; ring
      have h2 : Function.Periodic (fun t => F (l, t)) (2 * (2 * L)) := ha.periodic_two_mul
      have h3 := h2.int_mul m (t' + 2 * L)
      rw [show t' + 2 * L + (m : ℝ) * (2 * (2 * L)) = t by rw [h1]; push_cast; ring, hFa, he] at h3
      have h4 : F (l, t') = 0 := by
        have : (2 : ℂ) * F (l, t') = 0 := by linear_combination h3
        simpa using this
      exact hF0 _ _ h4
  · intro l t hd
    rcases eq_or_lt_of_le (hσ0 l) with hl | hl
    · have : (fun t => F (l, t)) = Z := funext (hFZ l hl.symm)
      rw [this] at hd; exact himm t hd
    · have hFd : DifferentiableAt ℝ (fun t => F (l, t)) t :=
        (hFs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (l, t))).differentiable
          (by simp) t
      have hZd : ∀ t, HasDerivAt (fun t => Z t ^ 2) (2 * Z t * deriv Z t) t := fun t => by
        exact ((hZ.differentiable (by simp) t).hasDerivAt.pow 2).congr_deriv (by norm_num)
      have hQd : ∀ t, HasDerivAt (fun t => F (l, t) ^ 2)
          ((1 - (σ l : ℂ)) * (2 * Z t * deriv Z t) + (σ l : ℂ) * (((Real.pi / L : ℝ) : ℂ) * I * C t)) t := by
        intro t
        have := ((hZd t).const_mul (1 - (σ l : ℂ))).add ((hCd t).const_mul (σ l : ℂ))
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => hFsq l s)
      refine (hsym l).deriv_ne hL _ hQd ?_ t ?_
      · intro a ha hz
        have hre := congrArg Complex.re hz
        have him := congrArg Complex.im hz
        rw [show (1 - (σ l : ℂ)) = ((1 - σ l : ℝ) : ℂ) by push_cast; ring, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc (((Real.pi / L : ℝ)) : ℂ),
          Complex.re_ofReal_mul,
          Complex.I_mul_re, hCim, Complex.zero_re] at hre
        rw [show (1 - (σ l : ℂ)) = ((1 - σ l : ℝ) : ℂ) by push_cast; ring, Complex.add_im,
          Complex.im_ofReal_mul, Complex.im_ofReal_mul, mul_assoc (((Real.pi / L : ℝ)) : ℂ),
          Complex.im_ofReal_mul, Complex.I_mul_im, hCre, Complex.zero_im] at him
        have hl1 := sub_nonneg.2 (hσ1 l)
        have hrd : HasDerivAt (fun t => (Z t ^ 2).re) (2 * Z a * deriv Z a).re a :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt a (hZd a)
        have hid : HasDerivAt (fun t => (Z t ^ 2).im) (2 * Z a * deriv Z a).im a :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt a (hZd a)
        rcases eq_or_lt_of_le ha.1 with h | h
        · -- at `0` the curve goes down
          subst h
          have h1 : (2 * Z 0 * deriv Z 0).im ≤ 0 := by
            have h2 := hid.hasDerivWithinAt (s := Ioi 0)
            rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
            refine le_of_tendsto h2 ?_
            filter_upwards [Ioo_mem_nhdsGT hL] with s hs
            rw [slope_def_field, hsq0.1, sub_zero, sub_zero]
            exact div_nonpos_of_nonpos_of_nonneg (hlow s hs).le hs.1.le
          simp only [mul_zero, zero_div, Real.cos_zero] at him
          nlinarith [mul_nonneg hl1 (neg_nonneg.2 h1), mul_pos hl hpiL]
        rcases eq_or_lt_of_le ha.2 with h' | h'
        · subst h'
          have h1 : 0 ≤ (2 * Z a * deriv Z a).im := by
            have h2 := hid.hasDerivWithinAt (s := Iio a)
            rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
            refine ge_of_tendsto h2 ?_
            filter_upwards [Ioo_mem_nhdsLT hL] with s hs
            rw [slope_def_field, hsqL.1, sub_zero]
            exact div_nonneg_of_nonpos (hlow s hs).le (by linarith [hs.2])
          rw [mul_div_assoc, div_self hL.ne', mul_one, Real.cos_pi] at him
          nlinarith [mul_nonneg hl1 h1, mul_pos hl hpiL]
        · have h1 : 0 ≤ (2 * Z a * deriv Z a).re := by
            have h2 := hrd.hasDerivWithinAt (s := Ioi a)
            rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
            refine ge_of_tendsto h2 ?_
            filter_upwards [Ioo_mem_nhdsGT h'] with s hs
            rw [slope_def_field]
            exact div_nonneg (sub_nonneg.2 (hmono ha ⟨by linarith [hs.1], hs.2.le⟩ hs.1).le)
              (by linarith [hs.1])
          have h3 := Real.sin_pos_of_mem_Ioo (hangO a ⟨h, h'⟩)
          nlinarith [mul_nonneg hl1 h1, mul_pos (mul_pos hl hpiL) h3]
      · have h1 := (hFd.hasDerivAt.pow 2).unique (hQd t)
        rw [hd] at h1
        simp only [mul_zero] at h1
        exact h1.symm
  · let E : ℝ → ℂ := fun t => Complex.exp ((Real.pi * t / (2 * L) : ℝ) * I)
    have hE2 : ∀ t, E t ^ 2 = -C t := by
      intro t
      simp only [E, C, neg_neg]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
    have hE0 : ∀ t, E t ≠ 0 := fun t => Complex.exp_ne_zero _
    have hEc : Continuous E := by
      simp only [E]; fun_prop
    have hF1 : ∀ t, F (1, t) ^ 2 = C t := fun t => by rw [hFsq, hσ11]; simp
    have hsq : ∀ t, (F (1, t) / E t) ^ 2 = -1 := by
      intro t
      rw [div_pow, hF1, hE2, div_neg, div_self]
      have := pow_ne_zero 2 (hF0 1 t); rwa [hF1] at this
    have hcont : Continuous fun t => F (1, t) / E t :=
      (hFs.continuous.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t))).div hEc hE0
    have hor : ∀ t, F (1, t) / E t = I ∨ F (1, t) / E t = -I := fun t => by
      apply sq_eq_sq_iff_eq_or_eq_neg.1; rw [hsq, Complex.I_sq]
    have hconst : ∀ t, F (1, t) / E t = F (1, 0) / E 0 := by
      intro t
      have hloc : IsLocallyConstant fun t => F (1, t) / E t := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        have h1 := hcont.continuousAt.eventually (Metric.ball_mem_nhds (F (1, x) / E x) one_pos)
        filter_upwards [h1] with y hy
        have hy' : ‖F (1, y) / E y - F (1, x) / E x‖ < 1 := by rwa [← dist_eq_norm]
        have hb : ‖(I : ℂ) - -I‖ = 2 := by
          rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_I]; norm_num
        rcases hor x with hx | hx <;> rcases hor y with hz | hz <;> rw [hx, hz] at hy' <;>
          rw [hx, hz]
        · rw [show -I - I = -(I - -I) by ring, norm_neg, hb] at hy'; norm_num at hy'
        · rw [hb] at hy'; norm_num at hy'
      exact hloc.apply_eq_of_preconnectedSpace t 0
    refine ⟨F (1, 0) / E 0, ?_, fun t => ?_⟩
    · rcases hor 0 with h | h <;> rw [h] <;> simp
    · rw [← hconst t]; exact (div_mul_cancel₀ _ (hE0 t)).symm

end PlanarIsotopy

open PlanarIsotopy

private theorem solution (L : ℝ) (hL : 0 < L) (Z : ℝ → ℂ) (hZ : ContDiff ℝ ∞ Z)
    (hanti : ∀ t, Z (t + 2 * L) = -Z t) (hrefl : ∀ t, Z (-t) = -(starRingEnd ℂ) (Z t))
    (h0 : ∀ t, Z t ≠ 0) (himm : ∀ t, deriv Z t ≠ 0)
    (hmono : StrictMonoOn (fun t => (Z t ^ 2).re) (Icc 0 L))
    (hlow : ∀ t ∈ Ioo 0 L, (Z t ^ 2).im < 0) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧ (∀ lam t, F (lam, t + 2 * L) = -F (lam, t)) ∧
      (∀ lam t, F (lam, t) ≠ 0) ∧
      (∀ lam t t', F (lam, t) = F (lam, t') → ∃ n : ℤ, t = t' + 4 * L * n) ∧
      (∀ lam t, deriv (fun t => F (lam, t)) t ≠ 0) ∧ (∀ t, F (0, t) = Z t) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ t : ℝ,
        F (1, t) = u * Complex.exp ((Real.pi * t / (2 * L) : ℝ) * Complex.I) :=
  exists_isotopy_of_strictMono_sq_aux L hL Z hZ hanti hrefl h0 himm hmono hlow

end

open Set
open scoped ContDiff

namespace PlanarIsotopy

/-- Let `Z : ℝ → ℂ` be a smooth immersed curve that avoids the origin, with `Z (t + 2 L) = -Z t` and
`Z (-t) = -conj (Z t)`. Suppose that on `[0, L]` the square `Z²` moves strictly to the right, and that it
lies strictly below the real axis on `(0, L)`. Then `Z` is isotopic to a round circle: there is a smooth
family of immersed curves `F (lam, ·)`, antipodal, avoiding the origin and injective modulo the period
`4 L`, from `F (0, ·) = Z` to `F (1, t) = u exp (i π t / (2 L))` with `|u| = 1`. -/
theorem exists_isotopy_of_strictMono_sq (L : ℝ) (hL : 0 < L) (Z : ℝ → ℂ) (hZ : ContDiff ℝ ∞ Z)
    (hanti : ∀ t, Z (t + 2 * L) = -Z t) (hrefl : ∀ t, Z (-t) = -(starRingEnd ℂ) (Z t))
    (h0 : ∀ t, Z t ≠ 0) (himm : ∀ t, deriv Z t ≠ 0)
    (hmono : StrictMonoOn (fun t => (Z t ^ 2).re) (Icc 0 L))
    (hlow : ∀ t ∈ Ioo 0 L, (Z t ^ 2).im < 0) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧ (∀ lam t, F (lam, t + 2 * L) = -F (lam, t)) ∧
      (∀ lam t, F (lam, t) ≠ 0) ∧
      (∀ lam t t', F (lam, t) = F (lam, t') → ∃ n : ℤ, t = t' + 4 * L * n) ∧
      (∀ lam t, deriv (fun t => F (lam, t)) t ≠ 0) ∧ (∀ t, F (0, t) = Z t) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ t : ℝ,
        F (1, t) = u * Complex.exp ((Real.pi * t / (2 * L) : ℝ) * Complex.I) := by
  first
  | exact _root_.solution L hL Z hZ hanti hrefl h0 himm hmono hlow
  | (apply _root_.solution <;> assumption)

end PlanarIsotopy
