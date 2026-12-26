import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_pushOff_of_isotopy

section




namespace HryniewiczCriterion

open Set
open scoped ContDiff

namespace T116HP

private theorem liou_comb (y v w : R4) (a b c : ℝ) :
    liouvilleForm y (a • y + b • v + c • w) = b * liouvilleForm y v + c * liouvilleForm y w := by
  simp [liouvilleForm]; ring

private theorem liou_Q2 (y : R4) : liouvilleForm y (quatQ2 y) = 0 := by
  simp [liouvilleForm, quatQ2]; ring

private theorem dot_comb (n y v w : R4) (a b c : ℝ) :
    dot4 n (a • y + b • v + c • w) = a * dot4 n y + b * dot4 n v + c * dot4 n w := by
  simp only [dot4, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem Q2_contDiff : ContDiff ℝ ∞ quatQ2 := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 2
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact (contDiff_apply ℝ ℝ 0).neg

/-- `Q₂ y` is not a multiple of `y`. -/
private theorem Q2_ne {y : R4} (hy : y ≠ 0) (e : ℝ) : quatQ2 y ≠ e • y := by
  intro h
  apply hy
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [quatQ2] at h0 h1 h2 h3
  have a3 : y 3 * (1 + e ^ 2) = 0 := by linear_combination h0 - e * h3
  have a2 : y 2 * (1 + e ^ 2) = 0 := by linear_combination h1 - e * h2
  have hp : (1 + e ^ 2) ≠ 0 := by positivity
  have b3 := (mul_eq_zero.1 a3).resolve_right hp
  have b2 := (mul_eq_zero.1 a2).resolve_right hp
  rw [b3] at h3; rw [b2] at h2
  ext i; fin_cases i
  · simp only [Pi.zero_apply]; show y 0 = 0; linarith
  · simp only [Pi.zero_apply]; show y 1 = 0; linarith
  · exact b2
  · exact b3

/-- The pointwise independence. -/
private theorem li {y X E n V : R4} {a b t : ℝ} (ha : 0 < a) (hV : V = a • X + b • E)
    (hlX : 0 < liouvilleForm y X) (hyE : LinearIndependent ℝ ![y, E])
    (h1 : dot4 n y = 0) (h2 : dot4 n E = 0) (h3 : dot4 n X = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : t = 1 ∨ 0 < liouvilleForm y V) :
    LinearIndependent ℝ ![y, V, quatQ2 y - (t * dot4 n (quatQ2 y)) • X] := by
  have hy : y ≠ 0 := hyE.ne_zero 0
  rw [LinearIndependent.pair_iff] at hyE
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at hg
  set c := dot4 n (quatQ2 y) with hc
  have e1 : g 0 • y + (g 1 * a - g 2 * (t * c)) • X + (g 1 * b) • E + g 2 • quatQ2 y = 0 := by
    rw [← hg, hV]; module
  have key : g 2 = 0 := by
    by_contra h
    have e2 : quatQ2 y = (-(g 2)⁻¹ * g 0) • y + (-(g 2)⁻¹ * (g 1 * a - g 2 * (t * c))) • X +
        (-(g 2)⁻¹ * (g 1 * b)) • E := by
      have : quatQ2 y = (g 2)⁻¹ • (g 2 • quatQ2 y) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
      rw [this, show g 2 • quatQ2 y = -(g 0 • y + (g 1 * a - g 2 * (t * c)) • X + (g 1 * b) • E) from
        eq_neg_of_add_eq_zero_right e1]
      module
    set p := (g 2)⁻¹ * g 1 with hp
    have e3 : quatQ2 y = (-(g 2)⁻¹ * g 0) • y + (t * c - p * a) • X + (-(p * b)) • E := by
      have q1 : -(g 2)⁻¹ * (g 1 * a - g 2 * (t * c)) = t * c - p * a := by
        rw [hp]; field_simp; ring
      have q2 : -(g 2)⁻¹ * (g 1 * b) = -(p * b) := by rw [hp]; ring
      rw [q1, q2] at e2; exact e2
    have hc2 : c = t * c - p * a := by
      have := congrArg (dot4 n) e3
      rw [dot_comb, h1, h2, h3] at this
      rw [hc]; rw [hc] at this; linarith
    have hl2 := congrArg (liouvilleForm y) e3
    rw [liou_Q2, liou_comb] at hl2
    have hpa : p = -(1 - t) * c / a := by field_simp; linarith
    have hVl : liouvilleForm y V = a * liouvilleForm y X + b * liouvilleForm y E := by
      rw [hV]; have := liou_comb y X E 0 a b; rwa [zero_smul, zero_add] at this
    have hc0 : c = 0 := by
      by_contra hc0
      have h5 : c * (a * liouvilleForm y X + (1 - t) * b * liouvilleForm y E) = 0 := by
        have h6 : p * a = -(1 - t) * c := by rw [hpa]; field_simp
        have h7 : t * c - p * a = c := hc2.symm
        rw [h7] at hl2
        have : a * (c * liouvilleForm y X + -(p * b) * liouvilleForm y E) = 0 := by rw [← hl2]; ring
        linear_combination this + (b * liouvilleForm y E) * h6
      have h6 := (mul_eq_zero.1 h5).resolve_left hc0
      rcases hl with h | h
      · rw [h] at h6; have := mul_pos ha hlX; linarith
      · rw [hVl] at h
        have h7 : 0 < t * (a * liouvilleForm y X) + (1 - t) * (a * liouvilleForm y X +
            b * liouvilleForm y E) := by
          rcases eq_or_lt_of_le ht0 with h8 | h8
          · rw [← h8]; linarith
          · have := mul_pos h8 (mul_pos ha hlX)
            have := mul_nonneg (sub_nonneg.2 ht1) h.le
            linarith
        linarith
    have hp0 : p = 0 := by rw [hpa, hc0]; simp
    rw [hc0, hp0] at e3
    exact Q2_ne hy (-(g 2)⁻¹ * g 0) (by rw [e3]; simp)
  rw [key] at e1
  simp only [zero_mul, sub_zero, zero_smul, add_zero] at e1
  have h4 : g 1 = 0 := by
    have := congrArg (dot4 n) e1
    rw [dot_comb, h1, h2, h3] at this
    simp [dot4] at this
    exact this.resolve_right ha.ne'
  rw [h4] at e1
  have h5 := hyE (g 0) 0 (by simpa using e1)
  intro i; fin_cases i
  · exact h5.1
  · exact h4
  · exact key

end T116HP

open T116HP

private theorem isLinkingNumber_pushOff_of_half_plane_isotopy_aux (m : ℤ) (Γ X E η : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hX : ContDiff ℝ ∞ (Function.uncurry X))
    (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hXper : ∀ τ s, X τ (s + 1) = X τ s)
    (hηper : ∀ τ s, η τ (s + 1) = η τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hlX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < liouvilleForm (Γ τ s) (X τ s))
    (hΓE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, E τ s])
    (hηΓ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (Γ τ s) = 0)
    (hηE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (E τ s) = 0)
    (hηX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (X τ s) = 1)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, ∃ a b : ℝ, 0 < a ∧ deriv (Γ τ) s = a • X τ s + b • E τ s)
    (hl0 : ∀ s, 0 < liouvilleForm (Γ 0 s) (deriv (Γ 0) s))
    (hl1 : ∀ s, 0 < liouvilleForm (Γ 1 s) (deriv (Γ 1) s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • quatQ2 (Γ 0 s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • quatQ2 (Γ 1 s))) m := by
  -- the frame `Q₂ Γ - w c X` along the loop with parameter `r`
  let G : ℝ → ℝ → ℝ → R4 := fun w r s =>
    quatQ2 (Γ r s) - (w * dot4 (η r s) (quatQ2 (Γ r s))) • X r s
  -- one step: `r` and `w` move
  have step : ∀ r w : ℝ → ℝ, ContDiff ℝ ∞ r → ContDiff ℝ ∞ w → (∀ τ ∈ Icc (0 : ℝ) 1, r τ ∈ Icc (0 : ℝ) 1) →
      (∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ w τ ∧ w τ ≤ 1 ∧ (w τ = 1 ∨ r τ = 0 ∨ r τ = 1)) →
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsLinkingNumber (fun s => radialNormalize (Γ (r 0) s))
          (fun s => radialNormalize (Γ (r 0) s + ε • G (w 0) (r 0) s)) m) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsLinkingNumber (fun s => radialNormalize (Γ (r 1) s))
          (fun s => radialNormalize (Γ (r 1) s + ε • G (w 1) (r 1) s)) m := by
    intro r w hr hw hr1 hw1 h
    have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (r p.1, p.2) := (hr.comp contDiff_fst).prodMk contDiff_snd
    have gΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ (r p.1) p.2 := hΓ.comp hp
    have gX : ContDiff ℝ ∞ fun p : ℝ × ℝ => X (r p.1) p.2 := hX.comp hp
    have gη : ContDiff ℝ ∞ fun p : ℝ × ℝ => η (r p.1) p.2 := hη.comp hp
    have gQ := Q2_contDiff.comp gΓ
    have gc : ContDiff ℝ ∞ fun p : ℝ × ℝ => dot4 (η (r p.1) p.2) (quatQ2 (Γ (r p.1) p.2)) :=
      ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp gη).mul ((contDiff_apply ℝ ℝ i).comp gQ)
    obtain ⟨ε₁, h1, H⟩ := isLinkingNumber_pushOff_of_isotopy (fun τ => Γ (r τ))
      (fun τ => G (w τ) (r τ)) gΓ (gQ.sub (((hw.comp contDiff_fst).mul gc).smul gX))
      (fun τ s => hΓper _ s) (fun τ s => by simp only [G, hΓper, hXper, hηper])
      (fun τ hτ => hinj _ (hr1 τ hτ)) (fun τ hτ s => by
        have hrr := hr1 τ hτ
        obtain ⟨a, b, ha, hab⟩ := hd _ hrr s
        obtain ⟨w0, w1, hww⟩ := hw1 τ hτ
        refine li ha hab (hlX _ hrr s) (hΓE _ hrr s) (hηΓ _ hrr s) (hηE _ hrr s) (hηX _ hrr s) w0 w1 ?_
        rcases hww with h | h | h
        · exact Or.inl h
        · right; rw [h]; exact hl0 s
        · right; rw [h]; exact hl1 s)
    obtain ⟨ε₂, h2, H2⟩ := h
    exact ⟨min ε₁ ε₂, lt_min h1 h2, fun ε h0 hε =>
      H ε h0 (hε.trans_le (min_le_left _ _)) _ (H2 ε h0 (hε.trans_le (min_le_right _ _)))⟩
  have hG0 : ∀ r s, G 0 r s = quatQ2 (Γ r s) := fun r s => by simp [G]
  have s1 := step (fun _ => 0) id contDiff_const contDiff_id (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun τ hτ => ⟨hτ.1, hτ.2, Or.inr (Or.inl rfl)⟩) (by simpa only [id, hG0] using hlink)
  have s2 := step id (fun _ => 1) contDiff_id contDiff_const (fun _ h => h)
    (fun τ hτ => ⟨zero_le_one, le_rfl, Or.inl rfl⟩) s1
  have s3 := step (fun _ => 1) (fun τ => 1 - τ) contDiff_const (contDiff_const.sub contDiff_id)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1], Or.inr (Or.inr rfl)⟩)
    (by simpa only [id, sub_zero] using s2)
  simpa only [sub_self, hG0] using s3

end HryniewiczCriterion

open HryniewiczCriterion

open Set
open scoped ContDiff

private theorem solution (m : ℤ) (Γ X E η : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hX : ContDiff ℝ ∞ (Function.uncurry X))
    (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hXper : ∀ τ s, X τ (s + 1) = X τ s)
    (hηper : ∀ τ s, η τ (s + 1) = η τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hlX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < liouvilleForm (Γ τ s) (X τ s))
    (hΓE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, E τ s])
    (hηΓ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (Γ τ s) = 0)
    (hηE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (E τ s) = 0)
    (hηX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (X τ s) = 1)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, ∃ a b : ℝ, 0 < a ∧ deriv (Γ τ) s = a • X τ s + b • E τ s)
    (hl0 : ∀ s, 0 < liouvilleForm (Γ 0 s) (deriv (Γ 0) s))
    (hl1 : ∀ s, 0 < liouvilleForm (Γ 1 s) (deriv (Γ 1) s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • quatQ2 (Γ 0 s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • quatQ2 (Γ 1 s))) m :=
  isLinkingNumber_pushOff_of_half_plane_isotopy_aux m Γ X E η hΓ hX hη hΓper hXper hηper hinj hlX hΓE hηΓ hηE hηX hd hl0 hl1 hlink

end

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- Self-linking numbers under isotopies that are not transverse. Let `Γ` be a smooth family of
`1`-periodic loops in `ℝ⁴ \ {0}`, embedded after radial projection for `τ ∈ [0, 1]`. Let `X`, `E`, `η` be
smooth families of vectors along the loops such that `λ₀(Γ, X) > 0`, `Γ` and `E` are linearly
independent, and the covector `η` vanishes on `Γ` and `E` and is `1` on `X`. Suppose that every velocity
`Γ'` lies in the open half-plane `{a X + b E : a > 0}`. If `Γ 0` and `Γ 1` are positively transverse to
`ker λ₀`, then a linking number of `Γ 0` with its small push-offs along `Q₂ Γ` is also one of `Γ 1`. -/
theorem isLinkingNumber_pushOff_of_half_plane_isotopy (m : ℤ) (Γ X E η : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hX : ContDiff ℝ ∞ (Function.uncurry X))
    (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hXper : ∀ τ s, X τ (s + 1) = X τ s)
    (hηper : ∀ τ s, η τ (s + 1) = η τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hlX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < liouvilleForm (Γ τ s) (X τ s))
    (hΓE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, E τ s])
    (hηΓ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (Γ τ s) = 0)
    (hηE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (E τ s) = 0)
    (hηX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (X τ s) = 1)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, ∃ a b : ℝ, 0 < a ∧ deriv (Γ τ) s = a • X τ s + b • E τ s)
    (hl0 : ∀ s, 0 < liouvilleForm (Γ 0 s) (deriv (Γ 0) s))
    (hl1 : ∀ s, 0 < liouvilleForm (Γ 1 s) (deriv (Γ 1) s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • quatQ2 (Γ 0 s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • quatQ2 (Γ 1 s))) m := by
  first
  | exact _root_.solution m Γ X E η hΓ hX hη hΓper hXper hηper hinj hlX hΓE hηΓ hηE hηX hd hl0 hl1 hlink
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
