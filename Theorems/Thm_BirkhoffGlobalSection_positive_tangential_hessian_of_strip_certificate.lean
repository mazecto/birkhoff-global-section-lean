import Definitions.Def_BirkhoffGlobalSection_StripCertificate
import Mathlib
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_of_position_bound
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_mono
import Theorems.Thm_BirkhoffGlobalSection_firstCriticalValue_eq_of_distance

section




namespace BirkhoffGlobalSection.StripCheck

namespace A3

/-- `A` represents `x` at the noise point `(d₁, d₂)`. -/
private def Rep (d1 d2 : ℝ) (A : A3) (x : ℝ) : Prop :=
  |x * (S : ℝ) - ((A.c : ℝ) + A.a * d1 + A.b * d2)| ≤ A.e

private theorem S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private theorem ab_cast (z : Int) : ((ab z : Int) : ℝ) = |(z : ℝ)| := by
  unfold ab; rw [Int.natCast_natAbs]; push_cast; rfl

variable {d1 d2 : ℝ}

private theorem rep_cst (n : Int) : Rep d1 d2 (cst n) ((n : ℝ) / S) := by
  have := S_pos.ne'
  unfold Rep cst; simp only; rw [div_mul_cancel₀ _ this]; simp

private theorem rep_add {A B : A3} {x y : ℝ} (hA : Rep d1 d2 A x) (hB : Rep d1 d2 B y) :
    Rep d1 d2 (add A B) (x + y) := by
  unfold Rep add at *; push_cast
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

private theorem rep_sub {A B : A3} {x y : ℝ} (hA : Rep d1 d2 A x) (hB : Rep d1 d2 B y) :
    Rep d1 d2 (sub A B) (x - y) := by
  unfold Rep sub at *; push_cast
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

private theorem rep_isc (n : Int) {A : A3} {x : ℝ} (hA : Rep d1 d2 A x) :
    Rep d1 d2 (isc n A) (n * x) := by
  unfold Rep isc at *; push_cast; rw [ab_cast]
  have := mul_le_mul_of_nonneg_left hA (abs_nonneg (n : ℝ))
  rw [← abs_mul] at this
  rw [show (n : ℝ) * x * S - ((n : ℝ) * A.c + n * A.a * d1 + n * A.b * d2) =
    n * (x * S - (A.c + A.a * d1 + A.b * d2)) by ring]
  exact this

private theorem fl (z : Int) : |(z : ℝ) / S - ((z / S : Int) : ℝ)| ≤ 1 := by
  have h1 : (S : Int) ≠ 0 := by norm_num [S]
  have h0 : (0 : Int) < S := by norm_num [S]
  have a1 := Int.ediv_mul_le z h1
  have a2 := Int.lt_ediv_add_one_mul_self z h0
  have b1 : ((z / S : Int) : ℝ) * S ≤ z := by exact_mod_cast a1
  have b2 : (z : ℝ) < (((z / S : Int) : ℝ) + 1) * S := by exact_mod_cast a2
  have c1 := (le_div_iff₀ S_pos).mpr b1
  have c2 := (div_lt_iff₀ S_pos).mpr b2
  rw [abs_le]; constructor <;> linarith

private theorem lin_le (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {A : A3} {x : ℝ} (hA : Rep d1 d2 A x) :
    |x * S - A.c| ≤ rad A := by
  unfold rad; push_cast; rw [ab_cast, ab_cast]
  have a1 : |(A.a : ℝ) * d1| ≤ |(A.a : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
  have a2 : |(A.b : ℝ) * d2| ≤ |(A.b : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
  unfold Rep at hA
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2, a1.1, a1.2, a2.1, a2.2]

private theorem rep_mul (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {A B : A3} {x y : ℝ} (hA : Rep d1 d2 A x)
    (hB : Rep d1 d2 B y) : Rep d1 d2 (mul A B) (x * y) := by
  have rA := lin_le h1 h2 hA
  have rB := lin_le h1 h2 hB
  have k1 := fl (A.c * B.c)
  have k2 := fl (A.c * B.a + B.c * A.a)
  have k3 := fl (A.c * B.b + B.c * A.b)
  have k4 := fl (ab A.c * B.e + ab B.c * A.e + rad A * rad B)
  have hS := S_pos
  unfold Rep mul at *
  simp only
  set E := ab A.c * B.e + ab B.c * A.e + rad A * rad B with hE
  have main : |x * S * (y * S) - (A.c * B.c + (A.c * B.a + B.c * A.a) * d1
      + (A.c * B.b + B.c * A.b) * d2)| ≤ (E : ℝ) := by
    have e : x * S * (y * S) - ((A.c : ℝ) * B.c + (A.c * B.a + B.c * A.a) * d1
        + (A.c * B.b + B.c * A.b) * d2) =
        A.c * (y * S - (B.c + B.a * d1 + B.b * d2)) + B.c * (x * S - (A.c + A.a * d1 + A.b * d2))
        + (x * S - A.c) * (y * S - B.c) := by ring
    rw [e, hE]; push_cast; rw [ab_cast, ab_cast]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul rA rB (abs_nonneg _) ((abs_nonneg _).trans rA)
  have main' : |x * y * S - ((A.c * B.c + (A.c * B.a + B.c * A.a) * d1
      + (A.c * B.b + B.c * A.b) * d2) / S)| ≤ (E : ℝ) / S := by
    have e : x * y * S - ((A.c * B.c + (A.c * B.a + B.c * A.a) * d1
      + (A.c * B.b + B.c * A.b) * d2) / S) = (x * S * (y * S) - (A.c * B.c + (A.c * B.a + B.c * A.a) * d1
      + (A.c * B.b + B.c * A.b) * d2)) / S := by field_simp
    rw [e, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right main hS.le
  have t2 : |((((A.c * B.a + B.c * A.a : Int) : ℝ)) / S - (((A.c * B.a + B.c * A.a) / S : Int) : ℝ)) * d1| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ k2 (abs_nonneg _) h1
  have t3 : |((((A.c * B.b + B.c * A.b : Int) : ℝ)) / S - (((A.c * B.b + B.c * A.b) / S : Int) : ℝ)) * d2| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ k3 (abs_nonneg _) h2
  push_cast at k1 k4 t2 t3 ⊢
  have e2 : ((A.c : ℝ) * B.c + (A.c * B.a + B.c * A.a) * d1 + (A.c * B.b + B.c * A.b) * d2) / S =
    (A.c : ℝ) * B.c / S + (A.c * B.a + B.c * A.a) / S * d1 + (A.c * B.b + B.c * A.b) / S * d2 := by ring
  rw [e2] at main'
  rw [abs_le] at *
  constructor <;> linarith [main'.1, main'.2, k1.1, k1.2, t2.1, t2.2, t3.1, t3.2, k4.1, k4.2]

private theorem lo_le (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {A : A3} {x : ℝ} (hA : Rep d1 d2 A x) :
    (lo A : ℝ) ≤ x * S := by
  have := (abs_le.mp (lin_le h1 h2 hA)).1
  unfold lo; push_cast; linarith

private theorem le_hi (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {A : A3} {x : ℝ} (hA : Rep d1 d2 A x) :
    x * S ≤ (hi A : ℝ) := by
  have := (abs_le.mp (lin_le h1 h2 hA)).2
  unfold hi; push_cast; linarith

end A3

open A3



private theorem sqrt_core {U u M e R : ℝ} (hu : 0 < u) (huM : u ^ 2 * M = 1) (hM : 0 < M) (he0 : 0 ≤ e)
    (heU : e ≤ U) (hR : |1 - U * U * M| ≤ R) (h : R ≤ e * (2 * U - e) * M) : |u - U| ≤ e := by
  by_contra hh
  push Not at hh
  have hfac : (u - U) * (u + U) * M = 1 - U * U * M := by linear_combination huM
  rcases lt_abs.mp hh with h1 | h1
  · have : e * (2 * U - e) * M < (u - U) * (u + U) * M := by
      refine mul_lt_mul_of_pos_right ?_ hM
      nlinarith
    linarith [(abs_le.mp hR).2]
  · have : e * (2 * U - e) * M < (U - u) * (u + U) * M := by
      refine mul_lt_mul_of_pos_right ?_ hM
      nlinarith
    have := (abs_le.mp hR).1
    nlinarith

private theorem rep_u {d1 d2 : ℝ} (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {M : A3} {m u : ℝ} (hM : Rep d1 d2 M m)
    (hu : 0 < u) (hum : u ^ 2 * m = 1) {u0 e : Int} (hok : uOK M u0 e = true) :
    Rep d1 d2 (uEnc M u0 e) u := by
  have hS := S_pos
  simp only [uOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hok
  set L := uLin M u0 with hL
  have hLe : L.e = 0 := rfl
  set U : ℝ := ((L.c : ℝ) + L.a * d1 + L.b * d2) / S with hU
  have rU : Rep d1 d2 L U := by
    unfold A3.Rep; rw [hU, div_mul_cancel₀ _ hS.ne', hLe]; simp
  have rρ := rep_sub (rep_cst (d1 := d1) (d2 := d2) S) (rep_mul h1 h2 (rep_mul h1 h2 rU rU) hM)
  rw [div_self hS.ne'] at rρ
  have hUl := lo_le h1 h2 rU
  have hMl := lo_le h1 h2 hM
  have hm : 0 < m := by
    by_contra hh; push Not at hh; nlinarith [sq_nonneg u]
  have hρ : |1 - U * U * m| ≤ (((ab (sub (cst S) (mul (mul L L) M)).c + rad (sub (cst S) (mul (mul L L) M)) : Int) : ℝ)) / S := by
    rw [le_div_iff₀ hS, show |1 - U * U * m| * (S : ℝ) = |(1 - U * U * m) * S| by
      rw [abs_mul, abs_of_pos hS]]
    push_cast; rw [ab_cast]
    have := lin_le h1 h2 rρ
    calc _ = |((1 - U * U * m) * S - ((sub (cst S) (mul (mul L L) M)).c : ℝ)) + (sub (cst S) (mul (mul L L) M)).c| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have c1' : (0 : ℝ) ≤ e := by exact_mod_cast c1
  have c2' : (e : ℝ) ≤ lo L := by exact_mod_cast c2
  have c3' : (0 : ℝ) < lo L := by exact_mod_cast c3
  have c4' : (0 : ℝ) < lo M := by exact_mod_cast c4
  have c5' : (((ab (sub (cst S) (mul (mul L L) M)).c + rad (sub (cst S) (mul (mul L L) M)) : Int) : ℝ)) * S * S
      ≤ e * (2 * lo L - e) * lo M := by exact_mod_cast c5
  have key : |u - U| ≤ (e : ℝ) / S := by
    refine sqrt_core hu hum hm (by positivity) ?_ hρ ?_
    · rw [div_le_iff₀ hS]; linarith
    · have q1 : (e : ℝ) * (2 * lo L - e) * lo M ≤ e * (2 * (U * S) - e) * (m * S) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) c1') hMl c4'.le ?_
        exact mul_nonneg c1' (by linarith)
      have q2 := c5'.trans q1
      rw [div_le_iff₀ hS]
      have e3 : (e : ℝ) / S * (2 * U - e / S) * m * S = e * (2 * (U * S) - e) * (m * S) / (S * S) := by
        field_simp
      rw [e3, le_div_iff₀ (by positivity)]
      linarith
  unfold A3.Rep uEnc
  simp only
  have : u * S - ((L.c : ℝ) + L.a * d1 + L.b * d2) = (u - U) * S := by
    rw [sub_mul, hU, div_mul_cancel₀ _ hS.ne']
  rw [this, abs_mul, abs_of_pos hS]
  rwa [le_div_iff₀ hS] at key

end BirkhoffGlobalSection.StripCheck

namespace BirkhoffGlobalSection.StripCheck

open A3

noncomputable section

private def nN (m C r w u : ℝ) : ℝ :=
  (1 - m) * (2 + r * r * r) + m * (r * (1 + r * r - 2 * (r * w) + 2 * u)) - C * r
private def nP (m C r w u : ℝ) : ℝ :=
  (1 - m) * (3 * (r * r)) + m * (1 + r * r - 2 * (r * w) + 2 * u + 2 * ((r * r - r * w) * (1 - u * u * u))) - C
private def nA (m C r w u : ℝ) : ℝ :=
  C - (1 - m) * (15 * (r * r)) - m * (1 + r * r - 2 * (r * w) + 2 * u
    + (1 - u * u * u) * (14 * (r * r) - 10 * (r * w))
    + 12 * ((r * r - r * w) * (r * r - r * w) * (u * u * u * (u * u))))
private def nD (m C r w u : ℝ) : ℝ :=
  C - (1 - m) * (3 * (r * r)) - m * (1 + r * r - 2 * (r * w) + 2 * u
    + (1 - u * u * u) * (2 * (r * r) + 2 * (r * w))
    + 12 * (r * r * (1 - w * w) * (u * u * u * (u * u))))
private def nB (m r w u : ℝ) : ℝ :=
  (-2) * (m * (3 * (1 - u * u * u) + 6 * ((r * r - r * w) * (u * u * u * (u * u)))))
private def eA (m C r w u σ k k' ma : ℝ) : ℝ :=
  nA m C r w u + r * (σ * (2 * nP m C r w u - σ * nN m C r w u)) - ma * (k * r + k' * nN m C r w u)
private def eD (m C r w u τ k k' mb : ℝ) : ℝ :=
  nD m C r w u + r * ((1 - w * w) * (τ * (4 * (r * (m * (1 - u * u * u))) - τ * nN m C r w u)))
    - mb * (k * r + k' * nN m C r w u)
private def eB (m C r w u σ τ : ℝ) : ℝ :=
  r * (nB m r w u + 2 * (σ * (r * (m * (1 - u * u * u)))) + τ * (nP m C r w u - σ * nN m C r w u))

private def PD (m C r w u σ τ k k' ma mb : ℝ) : Prop :=
  0 < eA m C r w u σ k k' ma ∧ 0 < eD m C r w u τ k k' mb ∧
    eB m C r w u σ τ ^ 2 * (1 - w * w) < eA m C r w u σ k k' ma * eD m C r w u τ k k' mb

private structure GeoRep (d1 d2 : ℝ) (g : Geo) (r w u : ℝ) : Prop where
  hr : Rep d1 d2 g.r r
  hs2 : Rep d1 d2 g.s2 (1 - w * w)
  ha0 : Rep d1 d2 g.a0 (2 + r * r * r)
  hrv : Rep d1 d2 g.rv (r * (1 + r * r - 2 * (r * w) + 2 * u))
  hr2 : Rep d1 d2 g.r2 (r * r)
  hp1 : Rep d1 d2 g.p1 (1 + r * r - 2 * (r * w) + 2 * u + 2 * ((r * r - r * w) * (1 - u * u * u)))
  hq : Rep d1 d2 g.q (1 - u * u * u)
  ha1 : Rep d1 d2 g.a1 (1 + r * r - 2 * (r * w) + 2 * u
    + (1 - u * u * u) * (14 * (r * r) - 10 * (r * w))
    + 12 * ((r * r - r * w) * (r * r - r * w) * (u * u * u * (u * u))))
  hd1 : Rep d1 d2 g.d1 (1 + r * r - 2 * (r * w) + 2 * u
    + (1 - u * u * u) * (2 * (r * r) + 2 * (r * w))
    + 12 * (r * r * (1 - w * w) * (u * u * u * (u * u))))
  hb1 : Rep d1 d2 g.b1 (3 * (1 - u * u * u) + 6 * ((r * r - r * w) * (u * u * u * (u * u))))

variable {d1 d2 : ℝ}

private theorem rep_S : Rep d1 d2 (cst S) 1 := by
  have := rep_cst (d1 := d1) (d2 := d2) S
  rwa [div_self S_pos.ne'] at this

private theorem rep_2S : Rep d1 d2 (cst (2 * S)) 2 := by
  have := rep_cst (d1 := d1) (d2 := d2) (2 * S)
  push_cast at this
  rwa [mul_div_assoc, div_self S_pos.ne', mul_one] at this

private theorem rep_1m (m : Int) : Rep d1 d2 (cst (S - m)) (1 - (m : ℝ) / S) := by
  have := rep_cst (d1 := d1) (d2 := d2) (S - m)
  push_cast at this
  rwa [sub_div, div_self S_pos.ne'] at this

private theorem rep_i (n : ℕ) [n.AtLeastTwo] {A : A3} {x : ℝ} (hA : Rep d1 d2 A x) :
    Rep d1 d2 (isc (OfNat.ofNat n : Int) A) ((OfNat.ofNat n : ℝ) * x) := by
  simpa using rep_isc (OfNat.ofNat n : Int) hA

private theorem geoM_rep (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {R W : A3} {r w : ℝ} (hr : Rep d1 d2 R r)
    (hw : Rep d1 d2 W w) : Rep d1 d2 (geoM R W) (1 + r * r - 2 * (r * w)) :=
  rep_sub (rep_add rep_S (rep_mul h1 h2 hr hr)) (rep_i 2 (rep_mul h1 h2 hr hw))

private theorem geo_rep (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {R W V : A3} {r w u : ℝ} (hr : Rep d1 d2 R r)
    (hw : Rep d1 d2 W w) (hu : Rep d1 d2 V u) : GeoRep d1 d2 (geo R W V) r w u := by
  have r2 := rep_mul h1 h2 hr hr
  have X := rep_mul h1 h2 hr hw
  have G := rep_sub r2 X
  have u2 := rep_mul h1 h2 hu hu
  have u3 := rep_mul h1 h2 u2 hu
  have u5 := rep_mul h1 h2 u3 u2
  have q := rep_sub rep_S u3
  have s2 := rep_sub rep_S (rep_mul h1 h2 hw hw)
  have v := rep_add (rep_sub (rep_add rep_S r2) (rep_i 2 X)) (rep_i 2 hu)
  exact ⟨hr, s2, rep_add rep_2S (rep_mul h1 h2 r2 hr), rep_mul h1 h2 hr v, r2,
    rep_add v (rep_i 2 (rep_mul h1 h2 G q)), q,
    rep_add (rep_add v (rep_mul h1 h2 q (rep_sub (rep_i 14 r2) (rep_i 10 X))))
      (rep_i 12 (rep_mul h1 h2 (rep_mul h1 h2 G G) u5)),
    rep_add (rep_add v (rep_mul h1 h2 q (rep_add (rep_i 2 r2) (rep_i 2 X))))
      (rep_i 12 (rep_mul h1 h2 (rep_mul h1 h2 r2 s2) u5)),
    rep_add (rep_i 3 q) (rep_i 6 (rep_mul h1 h2 G u5))⟩

private theorem twoN_rep (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (m C : Int) {g : Geo} {r w u : ℝ}
    (hg : GeoRep d1 d2 g r w u) : Rep d1 d2 (twoN m C g) (nN (m / S) (C / S) r w u) :=
  rep_sub (rep_add (rep_mul h1 h2 (rep_1m m) hg.ha0) (rep_mul h1 h2 (rep_cst m) hg.hrv))
    (rep_mul h1 h2 (rep_cst C) hg.hr)

private theorem neg_of_hi (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) {A : A3} {x : ℝ} (hA : Rep d1 d2 A x)
    (h : hi A < 0) : x < 0 := by
  have := le_hi h1 h2 hA
  have h' : (hi A : ℝ) < 0 := by exact_mod_cast h
  by_contra hh; push Not at hh
  have := mul_nonneg hh S_pos.le
  linarith

private theorem det_core {x y z s S a d b h : ℝ} (hS : 0 < S) (hx : a ≤ x * S) (hy : d ≤ y * S) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hz : |z * S| ≤ b) (hs : s * S ≤ h) (hs0 : 0 ≤ s) (hh : b * b * h < a * d * S) :
    z ^ 2 * s < x * y := by
  have h1 : (z * S) ^ 2 ≤ b * b := by
    rw [← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) hz
  have h2 : (z * S) ^ 2 * (s * S) ≤ b * b * h :=
    mul_le_mul h1 hs (by positivity) (mul_self_nonneg b)
  have h3 : a * d ≤ x * S * (y * S) := mul_le_mul hx hy hd (ha.trans hx)
  have h4 := mul_le_mul_of_nonneg_right h3 hS.le
  have h5 : (z ^ 2 * s) * S ^ 3 < (x * y) * S ^ 3 := by nlinarith
  exact lt_of_mul_lt_mul_right h5 (by positivity)

private theorem pd_sound (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (m C : Int) {g : Geo} {r w u : ℝ}
    (hg : GeoRep d1 d2 g r w u) (hw : w * w ≤ 1) (σ τ k k' ma mb : Int)
    (hok : pdOK m C g σ τ k k' ma mb = true) :
    PD (m / S) (C / S) r w u (σ / S) (τ / S) (k / S) (k' / S) (ma / S) (mb / S) := by
  simp only [pdOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨c1, c2⟩, c3⟩ := hok
  have N := twoN_rep h1 h2 m C hg
  have P := rep_sub (rep_add (rep_mul h1 h2 (rep_1m m) (rep_i 3 hg.hr2))
    (rep_mul h1 h2 (rep_cst m) hg.hp1)) (rep_cst C)
  have rF := rep_mul h1 h2 hg.hr (rep_mul h1 h2 (rep_cst m) hg.hq)
  have A := rep_sub (rep_sub (rep_cst C) (rep_mul h1 h2 (rep_1m m) (rep_i 15 hg.hr2)))
    (rep_mul h1 h2 (rep_cst m) hg.ha1)
  have D := rep_sub (rep_sub (rep_cst C) (rep_mul h1 h2 (rep_1m m) (rep_i 3 hg.hr2)))
    (rep_mul h1 h2 (rep_cst m) hg.hd1)
  have B : Rep d1 d2 (isc (-2) (mul (cst m) g.b1)) (nB (m / S) r w u) := by
    have := rep_isc (-2) (rep_mul h1 h2 (rep_cst m) hg.hb1)
    push_cast at this; exact this
  have mag := rep_add (rep_mul h1 h2 (rep_cst k) hg.hr) (rep_mul h1 h2 (rep_cst k') N)
  have σN := rep_mul h1 h2 (rep_cst σ) N
  have EA := rep_sub (rep_add A (rep_mul h1 h2 hg.hr (rep_mul h1 h2 (rep_cst σ)
    (rep_sub (rep_i 2 P) σN)))) (rep_mul h1 h2 (rep_cst ma) mag)
  have ED := rep_sub (rep_add D (rep_mul h1 h2 hg.hr (rep_mul h1 h2 hg.hs2 (rep_mul h1 h2 (rep_cst τ)
    (rep_sub (rep_i 4 rF) (rep_mul h1 h2 (rep_cst τ) N)))))) (rep_mul h1 h2 (rep_cst mb) mag)
  have EB := rep_mul h1 h2 hg.hr (rep_add (rep_add B (rep_i 2 (rep_mul h1 h2 (rep_cst σ) rF)))
    (rep_mul h1 h2 (rep_cst τ) (rep_sub P σN)))
  have hA := lo_le h1 h2 EA
  have hD := lo_le h1 h2 ED
  have hB := lin_le h1 h2 EB
  have hs := le_hi h1 h2 hg.hs2
  have hS := S_pos
  have c1' := (Int.cast_pos (R := ℝ)).mpr c1
  have c2' := (Int.cast_pos (R := ℝ)).mpr c2
  have c3' := (Int.cast_lt (R := ℝ)).mpr c3
  push_cast at c3'
  have pA : 0 < eA (m / S) (C / S) r w u (σ / S) (k / S) (k' / S) (ma / S) :=
    (mul_pos_iff_of_pos_right hS).mp (c1'.trans_le hA)
  have pD : 0 < eD (m / S) (C / S) r w u (τ / S) (k / S) (k' / S) (mb / S) :=
    (mul_pos_iff_of_pos_right hS).mp (c2'.trans_le hD)
  refine ⟨pA, pD, ?_⟩
  have hB1 := (abs_sub_abs_le_abs_sub _ _).trans hB
  exact det_core hS hA hD c1'.le c2'.le (by rw [bb]; push_cast; rw [ab_cast]; exact sub_le_iff_le_add'.mp hB1)
    hs (by linarith) c3'

/-- What a verified cell gives at a point. -/
private def Good (m1 C1 m2 C2 : Int) (r w u : ℝ) : Prop :=
  (nN (m1 / S) (C1 / S) r w u < 0 ∧ nN (m2 / S) (C2 / S) r w u < 0) ∨
  ∃ σ τ k k' ma mb : ℝ, 0 < k ∧ 0 < k' ∧ 1 ≤ k * k' ∧ 3 ≤ ma ∧ 1 ≤ mb ∧ 5 ≤ ma * mb ∧
    PD (m1 / S) (C1 / S) r w u σ τ k k' ma mb ∧ PD (m2 / S) (C2 / S) r w u σ τ k k' ma mb

private theorem noise {x : ℝ} {c h : Int} (hh : 0 ≤ h) (hx : |x * S - c| ≤ h) :
    ∃ d : ℝ, |d| ≤ 1 ∧ x * S = c + h * d := by
  rcases hh.eq_or_lt with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    rw [← h0] at hx; rw [Int.cast_zero] at hx; have := abs_nonpos_iff.mp hx; rw [mul_zero]; linarith
  · have h0' : (0 : ℝ) < h := by exact_mod_cast h0
    refine ⟨(x * S - c) / h, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos h0', div_le_one h0']; exact hx

private theorem chk_sound (m1 C1 m2 C2 : Int) (t : T) : ∀ rc hr wc hw : Int, 0 ≤ hr → 0 ≤ hw →
    chk m1 C1 m2 C2 t rc hr wc hw = true → ∀ r w u : ℝ, |r * S - rc| ≤ hr → |w * S - wc| ≤ hw →
    w * w ≤ 1 → 0 < u → u ^ 2 * (1 + r * r - 2 * (r * w)) = 1 → Good m1 C1 m2 C2 r w u := by
  have hS := S_pos
  induction t with
  | R a b iha ihb =>
    intro rc hr wc hw h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨he, ha, hb⟩ := hok
    have e : hr = 2 * (hr / 2) := by omega
    have e' : (hr : ℝ) = 2 * ((hr / 2 : Int) : ℝ) := by exact_mod_cast e
    rw [abs_le] at hr'
    rcases le_total (r * S) rc with hh | hh
    · refine iha _ _ _ _ (by omega) h2 ha r w u ?_ hw' hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hr'.1, hr'.2]
    · refine ihb _ _ _ _ (by omega) h2 hb r w u ?_ hw' hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hr'.1, hr'.2]
  | W a b iha ihb =>
    intro rc hr wc hw h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨he, ha, hb⟩ := hok
    have e : hw = 2 * (hw / 2) := by omega
    have e' : (hw : ℝ) = 2 * ((hw / 2 : Int) : ℝ) := by exact_mod_cast e
    rw [abs_le] at hw'
    rcases le_total (w * S) wc with hh | hh
    · refine iha _ _ _ _ h1 (by omega) ha r w u hr' ?_ hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hw'.1, hw'.2]
    · refine ihb _ _ _ _ h1 (by omega) hb r w u hr' ?_ hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hw'.1, hw'.2]
  | N u0 e =>
    intro rc hr wc hw h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨c1, c2⟩, c3⟩ := hok
    obtain ⟨d1, hd1, e1⟩ := noise h1 hr'
    obtain ⟨d2, hd2, e2⟩ := noise h2 hw'
    have rr : A3.Rep d1 d2 ⟨rc, hr, 0, 0⟩ r := by unfold A3.Rep; rw [e1]; simp
    have rw' : A3.Rep d1 d2 ⟨wc, 0, hw, 0⟩ w := by unfold A3.Rep; rw [e2]; simp
    have ru := rep_u hd1 hd2 (geoM_rep hd1 hd2 rr rw') hu hum c1
    have hg := geo_rep hd1 hd2 rr rw' ru
    exact Or.inl ⟨neg_of_hi hd1 hd2 (twoN_rep hd1 hd2 _ _ hg) c2, neg_of_hi hd1 hd2 (twoN_rep hd1 hd2 _ _ hg) c3⟩
  | P u0 e σ τ k k' ma mb =>
    intro rc hr wc hw h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, c2⟩, c3⟩ := hok
    obtain ⟨d1, hd1, e1⟩ := noise h1 hr'
    obtain ⟨d2, hd2, e2⟩ := noise h2 hw'
    have rr : A3.Rep d1 d2 ⟨rc, hr, 0, 0⟩ r := by unfold A3.Rep; rw [e1]; simp
    have rw' : A3.Rep d1 d2 ⟨wc, 0, hw, 0⟩ w := by unfold A3.Rep; rw [e2]; simp
    have ru := rep_u hd1 hd2 (geoM_rep hd1 hd2 rr rw') hu hum c1
    have hg := geo_rep hd1 hd2 rr rw' ru
    have k1' : (0 : ℝ) < k := by exact_mod_cast k1
    have k2' : (0 : ℝ) < k' := by exact_mod_cast k2
    have k3' : (S : ℝ) * S ≤ k * k' := by exact_mod_cast k3
    have k4' : 3 * (S : ℝ) ≤ ma := by exact_mod_cast k4
    have k5' : (S : ℝ) ≤ mb := by exact_mod_cast k5
    have k6' : 5 * (S : ℝ) * S ≤ ma * mb := by exact_mod_cast k6
    refine Or.inr ⟨σ / S, τ / S, k / S, k' / S, ma / S, mb / S, div_pos k1' hS, div_pos k2' hS, ?_, ?_, ?_, ?_,
      pd_sound hd1 hd2 _ _ hg hw1 _ _ _ _ _ _ c2, pd_sound hd1 hd2 _ _ hg hw1 _ _ _ _ _ _ c3⟩
    · rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ hS]; exact k4'
    · rw [le_div_iff₀ hS]; linarith
    · rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith

end

end BirkhoffGlobalSection.StripCheck

namespace BirkhoffGlobalSection.StripCheck

open A3 BirkhoffGlobalSection

noncomputable section

private theorem tangent_sq_inv {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    a ^ 2 + 2 / a + (2 * a - 2 / a ^ 2) * (x - a) ≤ x ^ 2 + 2 / x := by
  have e : x ^ 2 + 2 / x - (a ^ 2 + 2 / a + (2 * a - 2 / a ^ 2) * (x - a)) =
      (x - a) ^ 2 * (1 + 2 / (x * a ^ 2)) := by field_simp; ring
  have : 0 ≤ (x - a) ^ 2 * (1 + 2 / (x * a ^ 2)) := by positivity
  linarith

private theorem crit_sound {m C p : Int} (h : critOK m C p = true) :
    0 ≤ (m : ℝ) / S ∧ (m : ℝ) / S ≤ 1 ∧ 3 * ((m : ℝ) / S) < C / S ∧ ∀ x : ℝ, 0 < x → x < 1 →
      (C : ℝ) / S ≤ 1 / 25 + (1 - m / S) * (x ^ 2 + 2 / x) + m / S * ((1 - x) ^ 2 + 2 / (1 - x)) := by
  have hS := S_pos
  simp only [critOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1' : (0 : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) ≤ S := by exact_mod_cast h2
  have h3' : (0 : ℝ) < p := by exact_mod_cast h3
  have h4' : (0 : ℝ) < S - p := by exact_mod_cast h4
  have h5' : 3 * (m : ℝ) < C := by exact_mod_cast h5
  have h6' := (Int.cast_le (R := ℝ)).mpr h6
  push_cast at h6'
  rw [ab_cast] at h6'
  push_cast at h6'
  refine ⟨by positivity, (div_le_one hS).mpr h2', ?_, fun x hx0 hx1 => ?_⟩
  · rw [← mul_div_assoc]; exact div_lt_div_of_pos_right h5' hS
  generalize (S : ℝ) = s at *
  generalize (m : ℝ) = m at *
  generalize (C : ℝ) = C at *
  generalize (p : ℝ) = p at *
  have hq : 0 < 1 - p / s := by rw [sub_pos, div_lt_one hS]; linarith
  have t1 := mul_le_mul_of_nonneg_left (tangent_sq_inv hx0 (div_pos h3' hS))
    (by rw [sub_nonneg, div_le_one hS]; exact h2' : 0 ≤ 1 - m / s)
  have t2 := mul_le_mul_of_nonneg_left (tangent_sq_inv (sub_pos.mpr hx1) hq) (by positivity : 0 ≤ m / s)
  set W := (s - m) * (p ^ 3 - s ^ 3) * (s - p) ^ 2 - m * ((s - p) ^ 3 - s ^ 3) * p ^ 2 with hW
  set den := s ^ 2 * p ^ 2 * (s - p) ^ 2 with hden
  have hd : 0 < den := by positivity
  have hsl : (1 - m / s) * (2 * (p / s) - 2 / (p / s) ^ 2) - m / s * (2 * (1 - p / s) - 2 / (1 - p / s) ^ 2)
      = 2 * W / den := by
    have : 1 - p / s = (s - p) / s := by field_simp
    rw [this, hW, hden]; field_simp
  have hv : (1 - m / s) * ((p / s) ^ 2 + 2 / (p / s)) + m / s * ((1 - p / s) ^ 2 + 2 / (1 - p / s))
      = ((s - m) * (p ^ 3 + 2 * s ^ 3) * (s - p) + m * ((s - p) ^ 3 + 2 * s ^ 3) * p) / (s ^ 3 * p * (s - p)) := by
    have : 1 - p / s = (s - p) / s := by field_simp
    rw [this]; field_simp
  have hx : |x - p / s| ≤ 1 := by
    have a1 : 0 < p / s := by positivity
    rw [abs_le]; constructor <;> linarith
  have hsx : -(2 * |W| / den) ≤ 2 * W / den * (x - p / s) := by
    have : |2 * W / den * (x - p / s)| ≤ 2 * |W| / den := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hd, abs_two]
      exact mul_le_of_le_one_right (by positivity) hx
    exact (abs_le.mp this).1
  have hfin : C / s + 2 * |W| / den ≤ 1 / 25 +
      ((s - m) * (p ^ 3 + 2 * s ^ 3) * (s - p) + m * ((s - p) ^ 3 + 2 * s ^ 3) * p) / (s ^ 3 * p * (s - p)) := by
    generalize |W| = w at *
    generalize (s - m) * (p ^ 3 + 2 * s ^ 3) * (s - p) + m * ((s - p) ^ 3 + 2 * s ^ 3) * p = V at *
    have hz : 0 < 25 * s ^ 3 * p ^ 2 * (s - p) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hz
    have e1 : (C / s + 2 * w / den) * (25 * s ^ 3 * p ^ 2 * (s - p) ^ 2) =
        25 * C * s ^ 2 * p ^ 2 * (s - p) ^ 2 + 50 * s * w := by rw [hden]; field_simp; ring
    have e2 : (1 / 25 + V / (s ^ 3 * p * (s - p))) * (25 * s ^ 3 * p ^ 2 * (s - p) ^ 2) =
        25 * V * p * (s - p) + s ^ 3 * p ^ 2 * (s - p) ^ 2 := by field_simp; ring
    rw [e1, e2]; exact h6'
  rw [← hv] at hfin
  rw [← hsl] at hsx
  linarith

private theorem PD_mix {m1 C1 m2 C2 r w u σ τ k k' ma mb θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hw : w * w ≤ 1)
    (p1 : PD m1 C1 r w u σ τ k k' ma mb) (p2 : PD m2 C2 r w u σ τ k k' ma mb) :
    PD ((1 - θ) * m1 + θ * m2) ((1 - θ) * C1 + θ * C2) r w u σ τ k k' ma mb := by
  obtain ⟨a1, d1, e1⟩ := p1
  obtain ⟨a2, d2, e2⟩ := p2
  have eA' : eA ((1 - θ) * m1 + θ * m2) ((1 - θ) * C1 + θ * C2) r w u σ k k' ma =
    (1 - θ) * eA m1 C1 r w u σ k k' ma + θ * eA m2 C2 r w u σ k k' ma := by
    unfold eA nA nP nN; ring
  have eD' : eD ((1 - θ) * m1 + θ * m2) ((1 - θ) * C1 + θ * C2) r w u τ k k' mb =
    (1 - θ) * eD m1 C1 r w u τ k k' mb + θ * eD m2 C2 r w u τ k k' mb := by
    unfold eD nD nN; ring
  have eB' : eB ((1 - θ) * m1 + θ * m2) ((1 - θ) * C1 + θ * C2) r w u σ τ =
    (1 - θ) * eB m1 C1 r w u σ τ + θ * eB m2 C2 r w u σ τ := by
    unfold eB nB nP nN; ring
  unfold PD
  rw [eA', eD', eB']
  generalize eA m1 C1 r w u σ k k' ma = A1 at *
  generalize eA m2 C2 r w u σ k k' ma = A2 at *
  generalize eD m1 C1 r w u τ k k' mb = D1 at *
  generalize eD m2 C2 r w u τ k k' mb = D2 at *
  generalize eB m1 C1 r w u σ τ = B1 at *
  generalize eB m2 C2 r w u σ τ = B2 at *
  have hs : 0 ≤ 1 - w * w := by linarith
  generalize 1 - w * w = s at *
  rcases h0.eq_or_lt with h | h
  · subst h; simpa using ⟨a1, d1, e1⟩
  rcases h1.eq_or_lt with h' | h'
  · subst h'; simpa using ⟨a2, d2, e2⟩
  have hθ : 0 < 1 - θ := by linarith
  refine ⟨by positivity, by positivity, ?_⟩
  -- mixed term
  have hx : 2 * (B1 * B2 * s) ≤ A1 * D2 + A2 * D1 := by
    have q1 : (B1 * B2 * s) ^ 2 ≤ (A1 * D1) * (A2 * D2) := by
      have := mul_le_mul e1.le e2.le (by positivity) (by positivity)
      calc _ = B1 ^ 2 * s * (B2 ^ 2 * s) := by ring
        _ ≤ _ := this
    have q2 : (2 * (B1 * B2 * s)) ^ 2 ≤ (A1 * D2 + A2 * D1) ^ 2 := by
      nlinarith [sq_nonneg (A1 * D2 - A2 * D1)]
    exact le_of_sq_le_sq q2 (by positivity)
  have c1 := mul_lt_mul_of_pos_left e1 (by positivity : 0 < (1 - θ) ^ 2)
  have c2 := mul_lt_mul_of_pos_left e2 (by positivity : 0 < θ ^ 2)
  have c3 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1 - θ) * θ)
  nlinarith

private theorem quad_pos {A B D a b s : ℝ} (hA : 0 < A) (hdet : B ^ 2 * s ^ 2 < A * D) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < A * a ^ 2 + 2 * (s * B) * a * b + D * b ^ 2 := by
  have e : A * (A * a ^ 2 + 2 * (s * B) * a * b + D * b ^ 2) =
      (A * a + s * B * b) ^ 2 + (A * D - B ^ 2 * s ^ 2) * b ^ 2 := by ring
  have h : 0 < A * (A * a ^ 2 + 2 * (s * B) * a * b + D * b ^ 2) := by
    rw [e]
    have hd : 0 < A * D - B ^ 2 * s ^ 2 := by linarith
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by tauto
      subst hb
      have : 0 < (A * a) ^ 2 := by positivity
      simpa using this
    · have : 0 < b ^ 2 := by positivity
      positivity
  exact (mul_pos_iff_of_pos_left hA).mp h

private theorem onlyN_neg (m1 C1 m2 C2 : Int) (t : T) : ∀ rc hr wc hw : Int, onlyN t = true → 0 ≤ hr → 0 ≤ hw →
    chk m1 C1 m2 C2 t rc hr wc hw = true → ∀ r w u : ℝ, |r * S - rc| ≤ hr → |w * S - wc| ≤ hw →
    w * w ≤ 1 → 0 < u → u ^ 2 * (1 + r * r - 2 * (r * w)) = 1 →
    nN (m1 / S) (C1 / S) r w u < 0 ∧ nN (m2 / S) (C2 / S) r w u < 0 := by
  induction t with
  | R a b iha ihb =>
    intro rc hr wc hw hn h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, onlyN, Bool.and_eq_true, decide_eq_true_eq] at hok hn
    obtain ⟨he, ha, hb⟩ := hok
    have e : hr = 2 * (hr / 2) := by omega
    have e' : (hr : ℝ) = 2 * ((hr / 2 : Int) : ℝ) := by exact_mod_cast e
    rw [abs_le] at hr'
    rcases le_total (r * S) rc with hh | hh
    · refine iha _ _ _ _ hn.1 (by omega) h2 ha r w u ?_ hw' hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hr'.1, hr'.2]
    · refine ihb _ _ _ _ hn.2 (by omega) h2 hb r w u ?_ hw' hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hr'.1, hr'.2]
  | W a b iha ihb =>
    intro rc hr wc hw hn h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, onlyN, Bool.and_eq_true, decide_eq_true_eq] at hok hn
    obtain ⟨he, ha, hb⟩ := hok
    have e : hw = 2 * (hw / 2) := by omega
    have e' : (hw : ℝ) = 2 * ((hw / 2 : Int) : ℝ) := by exact_mod_cast e
    rw [abs_le] at hw'
    rcases le_total (w * S) wc with hh | hh
    · refine iha _ _ _ _ hn.1 h1 (by omega) ha r w u hr' ?_ hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hw'.1, hw'.2]
    · refine ihb _ _ _ _ hn.2 h1 (by omega) hb r w u hr' ?_ hw1 hu hum
      rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hw'.1, hw'.2]
  | N u0 e =>
    intro rc hr wc hw _ h1 h2 hok r w u hr' hw' hw1 hu hum
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨c1, c2⟩, c3⟩ := hok
    obtain ⟨d1, hd1, e1⟩ := noise h1 hr'
    obtain ⟨d2, hd2, e2⟩ := noise h2 hw'
    have rr : A3.Rep d1 d2 ⟨rc, hr, 0, 0⟩ r := by unfold A3.Rep; rw [e1]; simp
    have rw' : A3.Rep d1 d2 ⟨wc, 0, hw, 0⟩ w := by unfold A3.Rep; rw [e2]; simp
    have hg := geo_rep hd1 hd2 rr rw' (rep_u hd1 hd2 (geoM_rep hd1 hd2 rr rw') hu hum c1)
    exact ⟨neg_of_hi hd1 hd2 (twoN_rep hd1 hd2 _ _ hg) c2, neg_of_hi hd1 hd2 (twoN_rep hd1 hd2 _ _ hg) c3⟩
  | P => intro _ _ _ _ hn; simp [onlyN] at hn

private theorem nN_mix (m1 C1 m2 C2 θ r w u : ℝ) : nN ((1 - θ) * m1 + θ * m2) ((1 - θ) * C1 + θ * C2) r w u =
    (1 - θ) * nN m1 C1 r w u + θ * nN m2 C2 r w u := by unfold nN; ring

private theorem mix_neg {θ a b : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ha : a < 0) (hb : b < 0) :
    (1 - θ) * a + θ * b < 0 := by
  rcases h0.eq_or_lt with h | h
  · subst h; simpa using ha
  · have := mul_neg_of_pos_of_neg h hb
    have := mul_nonneg_of_nonpos_of_nonpos (by linarith : θ - 1 ≤ 0) ha.le
    linarith

private theorem polar {r X Y u : ℝ} (hr : 0 < r) (h : X ^ 2 + Y ^ 2 = r ^ 2)
    (hum : u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1) :
    X = r * (X / r) ∧ Y = r * (Y / r) ∧ (Y / r) ^ 2 = 1 - X / r * (X / r) ∧ X / r * (X / r) ≤ 1 ∧
      |X / r * (S : ℝ) - ((0 : Int) : ℝ)| ≤ ((S : Int) : ℝ) ∧
      u ^ 2 * (1 + r * r - 2 * (r * (X / r))) = 1 := by
  have hS := S_pos
  have e1 : X = r * (X / r) := by field_simp
  have e2 : Y = r * (Y / r) := by field_simp
  have e3 : (Y / r) ^ 2 = 1 - X / r * (X / r) := by field_simp; linarith
  have e4 : X / r * (X / r) ≤ 1 := by linarith [sq_nonneg (Y / r)]
  refine ⟨e1, e2, e3, e4, ?_, ?_⟩
  · rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos hS]
    exact mul_le_of_le_one_left hS.le (abs_le_one_iff_mul_self_le_one.mpr e4)
  · rw [← e1]; linear_combination hum - u ^ 2 * h

set_option maxHeartbeats 800000 in
private theorem cert_aux (m1 C1 p1 m2 C2 p2 h : Int) (t b : T) (hok : certOK m1 C1 p1 m2 C2 p2 h t b = true)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlo : (m2 : ℝ) / S ≤ μ) (hhi : μ ≤ (m1 : ℝ) / S) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by
  have hS := S_pos
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, hh⟩, hn⟩, ht⟩, hb⟩ := hok
  obtain ⟨-, -, l1, g1⟩ := crit_sound k1
  obtain ⟨-, -, l2, g2⟩ := crit_sound k2
  obtain ⟨θ, h0, h1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ = (1 - θ) * (m1 / S) + θ * (m2 / S) := by
    rcases (hlo.trans hhi).eq_or_lt with e | e
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have hd : 0 < (m1 : ℝ) / S - m2 / S := by linarith
      exact ⟨((m1 : ℝ) / S - μ) / (m1 / S - m2 / S), div_nonneg (by linarith) hd.le,
        (div_le_one hd).mpr (by linarith), by
          have := div_mul_cancel₀ ((m1 : ℝ) / S - μ) hd.ne'
          linear_combination this⟩
  set C : ℝ := (1 - θ) * (C1 / S) + θ * (C2 / S) with hC
  set c : ℝ := (C - μ * (1 - μ)) / 2 with hc
  have hCc : 2 * c + μ * (1 - μ) = C := by rw [hc]; ring
  obtain ⟨d, hd0, hd1, hval⟩ := firstCriticalValue_eq_of_distance μ hμ0 hμ1
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hle : c ≤ 1 / 50 - firstCriticalValue μ := by
    have a1 := mul_le_mul_of_nonneg_left (g1 d hd0 hd1) h1θ
    have a2 := mul_le_mul_of_nonneg_left (g2 d hd0 hd1) h0
    have : C ≤ 1 / 25 + ((1 - μ) * (d ^ 2 + 2 / d) + μ * ((1 - d) ^ 2 + 2 / (1 - d))) := by
      calc C ≤ _ := add_le_add a1 a2
        _ = _ := by rw [hθ]; ring
    rw [← hval] at this
    linarith
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  refine positive_tangential_hessian_mono μ c _ hμ1 hle
    (positive_tangential_hessian_of_position_bound μ c (2 * h / S) ?_ (by positivity) ?_ ?_)
  · have a1 := mul_le_mul_of_nonneg_left l1.le h1θ
    have a2 := mul_le_mul_of_nonneg_left l2.le h0
    have : 3 * μ < C := by
      rcases h0.eq_or_lt with e | e
      · rw [hθ, hC, ← e]; linarith
      · have := mul_lt_mul_of_pos_left l2 e
        rw [hC]; nth_rewrite 1 [hθ]; linarith
    linarith
  · intro X Y u hXY hu hum
    rw [hCc]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := polar (by positivity : (0 : ℝ) < 2 * h / S) hXY hum
    have := onlyN_neg m1 C1 m2 C2 b _ _ _ _ hn le_rfl (by norm_num [S]) hb (2 * h / S) _ u
      (by push_cast; rw [div_mul_cancel₀ _ hS.ne']; simp) e5 e4 hu e6
    have hm := mix_neg h0 h1 this.1 this.2
    rw [← nN_mix, ← hθ, ← hC] at hm
    unfold nN at hm
    rw [← e1] at hm
    linarith
  · intro r X Y u hr0 hrR hXY hu hum hN a b' hab
    simp only [hCc] at hN ⊢
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := polar hr0 hXY hum
    have hrc : |r * (S : ℝ) - ((h : Int) : ℝ)| ≤ (h : ℝ) := by
      have := (lt_div_iff₀ hS).mp hrR
      have := mul_pos hr0 hS
      rw [abs_le]; constructor <;> linarith
    generalize hwd : X / r = w at *
    generalize hsd : Y / r = s at *
    subst e1 e2
    rcases chk_sound m1 C1 m2 C2 t h h 0 S hh.le (by norm_num [S]) ht r w u hrc e5 e4 hu e6 with hg | hg
    · exfalso
      have hm := mix_neg h0 h1 hg.1 hg.2
      rw [← nN_mix, ← hθ, ← hC] at hm
      unfold nN at hm
      linarith
    · obtain ⟨σ, τ, k, k', ma, mb, q1, q2, q3, q4, q5, q6, P1, P2⟩ := hg
      have hP := PD_mix h0 h1 e4 P1 P2
      rw [← hθ, ← hC] at hP
      obtain ⟨pA, pD, pB⟩ := hP
      have hq := quad_pos (s := s) (a := a) (b := b') pA (by rw [← e3] at pB; exact pB) hab
      refine ⟨σ * a + τ * s * b', k, k', ma * a ^ 2 + mb * b' ^ 2, q1, q2, q3, by positivity, ?_, ?_⟩
      · have z1 := mul_le_mul_of_nonneg_right (mul_le_mul q4 q4 (by norm_num) (by linarith)) (by positivity : 0 ≤ a ^ 4)
        have z2 := mul_le_mul_of_nonneg_right q6 (by positivity : 0 ≤ a ^ 2 * b' ^ 2)
        have z3 := mul_le_mul_of_nonneg_right (mul_le_mul q5 q5 (by norm_num) (by linarith)) (by positivity : 0 ≤ b' ^ 4)
        nlinarith
      · unfold eA eD eB nA nB nD nP nN at hq
        rw [← e3] at hq
        linear_combination hq / 2

end

end BirkhoffGlobalSection.StripCheck

open BirkhoffGlobalSection

open StripCheck in
private theorem solution (m1 C1 p1 m2 C2 p2 h : Int) (t b : T)
    (hok : certOK m1 C1 p1 m2 C2 p2 h t b = true)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlo : (m2 : ℝ) / S ≤ μ) (hhi : μ ≤ (m1 : ℝ) / S) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) :=
  BirkhoffGlobalSection.StripCheck.cert_aux m1 C1 p1 m2 C2 p2 h t b hok μ hμ0 hμ1 hlo hhi

end

namespace BirkhoffGlobalSection

open StripCheck in
/-- If the finite test `certOK` succeeds for the mass ratios `m1/S` and `m2/S`, then for every mass ratio
between them the selected component at energy `firstCriticalValue μ - 1/50` has positive tangential
Hessian. -/
theorem positive_tangential_hessian_of_strip_certificate (m1 C1 p1 m2 C2 p2 h : Int) (t b : T)
    (hok : certOK m1 C1 p1 m2 C2 p2 h t b = true)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlo : (m2 : ℝ) / S ≤ μ) (hhi : μ ≤ (m1 : ℝ) / S) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by
  first
  | exact _root_.solution m1 C1 p1 m2 C2 p2 h t b hok μ hμ0 hμ1 hlo hhi
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
