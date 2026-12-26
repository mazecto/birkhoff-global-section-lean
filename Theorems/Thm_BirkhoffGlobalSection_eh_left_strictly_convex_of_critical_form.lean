import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHSubcritical
import Definitions.Def_BirkhoffGlobalSection_EHCriticalForm
import Theorems.Thm_BirkhoffGlobalSection_radial_derivative_pos_of_tangential_hessian_pos
import Theorems.Thm_BirkhoffGlobalSection_firstCriticalValue_eq_of_distance

section




/-!
# Derivatives of the elliptic-hyperbolic Hamiltonian

`G = |P|²/2 - N/2`, `P = (y₁ + sin 2x₂/8, y₂ + sinh 2x₁/8)`, `N = nF (2μ-1) k (cosh x₁) (cos x₂)`.
-/

namespace BirkhoffGlobalSection.EHDer

open BirkhoffGlobalSection BirkhoffGlobalSection.EHForm

noncomputable section

/-- The constant `c + (1 - m²)/8`, `m = 2μ - 1`. -/
private def kk (μ c : ℝ) : ℝ := c + (1 - (2 * μ - 1) ^ 2) / 8

private theorem eh_eq (μ c : ℝ) (s : Phase) :
    ehLeftHamiltonian μ c s = ((s 2 + Real.sin (2 * s 1) / 8) ^ 2 + (s 3 + Real.sinh (2 * s 0) / 8) ^ 2) / 2
      - nF (2 * μ - 1) (kk μ c) (Real.cosh (s 0)) (Real.cos (s 1)) / 2 := by
  unfold ehLeftHamiltonian nF kk
  simp only
  rw [Real.sinh_two_mul, Real.sin_two_mul]
  have h1 := Real.sinh_sq (s 0)
  have h2 := Real.sin_sq (s 1)
  linear_combination (-(Real.cosh (s 0) ^ 2) / 32) * h1 - (Real.cos (s 1) ^ 2 / 32) * h2

/-- First derivative in closed form. -/
private def E1 (m k : ℝ) (s v : Phase) : ℝ :=
  (s 2 + Real.sin (2 * s 1) / 8) * (v 2 + Real.cos (2 * s 1) / 4 * v 1) +
    (s 3 + Real.sinh (2 * s 0) / 8) * (v 3 + Real.cosh (2 * s 0) / 4 * v 0) -
    (nFa m k (Real.cosh (s 0)) (Real.cos (s 1)) * Real.sinh (s 0) * v 0
      - nFb m k (Real.cosh (s 0)) (Real.cos (s 1)) * Real.sin (s 1) * v 1) / 2

/-- Second derivative in closed form. -/
private def E2 (m k : ℝ) (s v : Phase) : ℝ :=
  (v 2 + Real.cos (2 * s 1) / 4 * v 1) ^ 2 + (v 3 + Real.cosh (2 * s 0) / 4 * v 0) ^ 2
    + (s 3 + Real.sinh (2 * s 0) / 8) * (Real.sinh (2 * s 0) / 2) * v 0 ^ 2
    - (s 2 + Real.sin (2 * s 1) / 8) * (Real.sin (2 * s 1) / 2) * v 1 ^ 2
    - N2 m k (Real.cosh (s 0)) (Real.cos (s 1)) (Real.sinh (s 0)) (Real.sin (s 1)) (v 0) (v 1) / 2

private theorem eh_contDiff (μ c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (ehLeftHamiltonian μ c) := by
  unfold ehLeftHamiltonian; fun_prop

private theorem d_nF {m k : ℝ} {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => nF m k (a t) (b t)) (nFa m k (a t) (b t) * a' + nFb m k (a t) (b t) * b') t := by
  have h := (((ha.sub (hb.const_mul m)).sub (((ha.pow 2).sub (hb.pow 2)).const_mul (k / 2))).add
    (((ha.pow 4).sub (hb.pow 4)).div_const 16)).add
    ((((ha.pow 3).mul hb).sub (ha.mul (hb.pow 3))).const_mul (m / 8))
  refine (h.congr_deriv ?_)
  simp only [nFa, nFb, Pi.pow_apply]; push_cast; ring

private theorem d_nFa {m k : ℝ} {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => nFa m k (a t) (b t)) (nFaa m k (a t) (b t) * a' + nFab m (a t) (b t) * b') t := by
  have h := ((((hasDerivAt_const t (1 : ℝ)).sub (ha.const_mul k)).add ((ha.pow 3).div_const 4))).add
    ((((ha.pow 2).const_mul 3 |>.mul hb).sub (hb.pow 3)).const_mul (m / 8))
  refine (h.congr_deriv ?_)
  simp only [nFaa, nFab, Pi.pow_apply]; push_cast; ring

private theorem d_nFb {m k : ℝ} {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => nFb m k (a t) (b t)) (nFab m (a t) (b t) * a' + nFbb m k (a t) (b t) * b') t := by
  have h := ((((hasDerivAt_const t (-m)).add (hb.const_mul k)).sub ((hb.pow 3).div_const 4))).add
    (((ha.pow 3).sub ((ha.const_mul 3).mul (hb.pow 2))).const_mul (m / 8))
  refine (h.congr_deriv ?_)
  simp only [nFbb, nFab, Pi.pow_apply]; push_cast; ring

private theorem lin (a k : ℝ) : HasDerivAt (fun t : ℝ => a + t * k) k 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add a

private theorem lin2 (a k : ℝ) : HasDerivAt (fun t : ℝ => 2 * (a + t * k)) (2 * k) 0 := (lin a k).const_mul 2

private theorem fderiv_eh (μ c : ℝ) (s v : Phase) :
    fderiv ℝ (ehLeftHamiltonian μ c) s v = E1 (2 * μ - 1) (kk μ c) s v := by
  have hd : DifferentiableAt ℝ (ehLeftHamiltonian μ c) s :=
    (eh_contDiff μ c (n := 1)).differentiable one_ne_zero s
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  have e : (fun t : ℝ => ehLeftHamiltonian μ c (s + t • v)) = fun t =>
      ((s 2 + t * v 2 + Real.sin (2 * (s 1 + t * v 1)) / 8) ^ 2 +
        (s 3 + t * v 3 + Real.sinh (2 * (s 0 + t * v 0)) / 8) ^ 2) / 2 -
      nF (2 * μ - 1) (kk μ c) (Real.cosh (s 0 + t * v 0)) (Real.cos (s 1 + t * v 1)) / 2 := by
    funext t; rw [eh_eq]; simp
  rw [e]
  have hP1 := ((lin (s 2) (v 2)).add ((lin2 (s 1) (v 1)).sin.div_const 8))
  have hP2 := ((lin (s 3) (v 3)).add ((lin2 (s 0) (v 0)).sinh.div_const 8))
  have hN := (d_nF (m := 2 * μ - 1) (k := kk μ c) (lin (s 0) (v 0)).cosh (lin (s 1) (v 1)).cos).div_const 2
  have h := (((hP1.pow 2).add (hP2.pow 2)).div_const 2).sub hN
  have h' : HasDerivAt (fun t : ℝ => ((s 2 + t * v 2 + Real.sin (2 * (s 1 + t * v 1)) / 8) ^ 2 +
      (s 3 + t * v 3 + Real.sinh (2 * (s 0 + t * v 0)) / 8) ^ 2) / 2 -
      nF (2 * μ - 1) (kk μ c) (Real.cosh (s 0 + t * v 0)) (Real.cos (s 1 + t * v 1)) / 2) _ 0 := h
  rw [h'.deriv]
  simp [E1]
  ring

private theorem hess_eh (μ c : ℝ) (s v : Phase) :
    fderiv ℝ (fun x => fderiv ℝ (ehLeftHamiltonian μ c) x v) s v = E2 (2 * μ - 1) (kk μ c) s v := by
  have e : (fun x => fderiv ℝ (ehLeftHamiltonian μ c) x v) = fun x => E1 (2 * μ - 1) (kk μ c) x v := by
    funext x; exact fderiv_eh μ c x v
  rw [e]
  have hd : DifferentiableAt ℝ (fun x => E1 (2 * μ - 1) (kk μ c) x v) s := by
    unfold E1 nFa nFb; fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  have hP1 := ((lin (s 2) (v 2)).add ((lin2 (s 1) (v 1)).sin.div_const 8))
  have hP2 := ((lin (s 3) (v 3)).add ((lin2 (s 0) (v 0)).sinh.div_const 8))
  have hZ1 := (((lin2 (s 1) (v 1)).cos.div_const 4).mul_const (v 1)).const_add (v 2)
  have hZ2 := (((lin2 (s 0) (v 0)).cosh.div_const 4).mul_const (v 0)).const_add (v 3)
  have ha := (lin (s 0) (v 0)).cosh
  have hb := (lin (s 1) (v 1)).cos
  have hW1 := ((d_nFa (m := 2 * μ - 1) (k := kk μ c) ha hb).mul (lin (s 0) (v 0)).sinh).mul_const (v 0)
  have hW2 := ((d_nFb (m := 2 * μ - 1) (k := kk μ c) ha hb).mul (lin (s 1) (v 1)).sin).mul_const (v 1)
  have h := ((hP1.mul hZ1).add (hP2.mul hZ2)).sub ((hW1.sub hW2).div_const 2)
  have h' : HasDerivAt (fun t : ℝ => E1 (2 * μ - 1) (kk μ c) (s + t • v) v) _ 0 :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [E1])
  rw [h'.deriv]
  simp [E2, N2]
  ring

end

end BirkhoffGlobalSection.EHDer

/-!
# Convexity of the elliptic-hyperbolic component from a condition at one level
-/

namespace BirkhoffGlobalSection.EHRed

open BirkhoffGlobalSection BirkhoffGlobalSection.EHDer BirkhoffGlobalSection.EHForm Set

noncomputable section

private theorem tang_core {m k₀ k a b sh sn x y P1 P2 ζ1 ζ2 : ℝ} (hk : k₀ ≤ k) (hD : 0 ≤ a ^ 2 - b ^ 2)
    (hsh : sh ^ 2 = a ^ 2 - 1) (hsn : sn ^ 2 = 1 - b ^ 2)
    (hN0 : 0 < nF m k₀ a b) (hC : CritForm m k₀ a b) (hN : nF m k a b = P1 ^ 2 + P2 ^ 2)
    (ht : P1 * ζ1 + P2 * ζ2 - (nFa m k a b * sh * x - nFb m k a b * sn * y) / 2 = 0)
    (hv : x ≠ 0 ∨ y ≠ 0) :
    0 < ζ1 ^ 2 + ζ2 ^ 2 + P2 * (a * sh) * x ^ 2 - P1 * (b * sn) * y ^ 2 - N2 m k a b sh sn x y / 2 := by
  obtain ⟨h1, h2⟩ := hC sh sn x y hsh hsn hv
  set N₀ := nF m k₀ a b with hN₀
  set L := nFa m k₀ a b * sh * x - nFb m k₀ a b * sn * y with hL
  set κ := (k - k₀) / 2 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith
  set τ := L / (2 * N₀) with hτ
  have e1 : nF m k a b = N₀ - κ * (a ^ 2 - b ^ 2) := by rw [hN₀, hκ]; unfold nF; ring
  have e2 : nFa m k a b * sh * x - nFb m k a b * sn * y = L - κ * (2 * (a * sh * x + b * sn * y)) := by
    rw [hL, hκ]; unfold nFa nFb; ring
  have e3 : N2 m k a b sh sn x y = N2 m k₀ a b sh sn x y
      - κ * (2 * ((2 * a ^ 2 - 1) * x ^ 2 + (2 * b ^ 2 - 1) * y ^ 2)) := by
    rw [hκ]; unfold N2 nFa nFb nFaa nFbb
    linear_combination (-(k - k₀) * x ^ 2) * hsh + ((k - k₀) * y ^ 2) * hsn
  have hP : P1 ^ 2 + P2 ^ 2 ≤ N₀ := by
    rw [← hN, e1]; linarith [mul_nonneg hκ0 hD]
  set g := Real.sqrt N₀ with hg
  have hg2 : g ^ 2 = N₀ := Real.sq_sqrt hN0.le
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have b1 : |P1| ≤ g := Real.abs_le_sqrt (by nlinarith [sq_nonneg P2])
  have b2 : |P2| ≤ g := Real.abs_le_sqrt (by nlinarith [sq_nonneg P1])
  have c1 : -(g * |a * sh|) * x ^ 2 ≤ P2 * (a * sh) * x ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
    have := mul_le_mul_of_nonneg_right b2 (abs_nonneg (a * sh))
    rw [← abs_mul] at this
    linarith [neg_abs_le (P2 * (a * sh))]
  have c2 : -(g * |b * sn|) * y ^ 2 ≤ -(P1 * (b * sn)) * y ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg y)
    have := mul_le_mul_of_nonneg_right b1 (abs_nonneg (b * sn))
    rw [← abs_mul] at this
    linarith [le_abs_self (P1 * (b * sn))]
  have c3 : τ * (L - κ * (2 * (a * sh * x + b * sn * y))) - τ ^ 2 * (N₀ - κ * (a ^ 2 - b ^ 2))
      ≤ ζ1 ^ 2 + ζ2 ^ 2 := by
    rw [← e1, ← e2, hN]
    have h3 : nFa m k a b * sh * x - nFb m k a b * sn * y = 2 * (P1 * ζ1 + P2 * ζ2) := by linarith
    rw [h3]
    linarith [sq_nonneg (ζ1 - τ * P1), sq_nonneg (ζ2 - τ * P2)]
  have c4 : L ^ 2 / (4 * N₀) = τ * L - τ ^ 2 * N₀ := by rw [hτ]; field_simp; ring
  have c5 : L / N₀ = 2 * τ := by rw [hτ]; field_simp
  rw [c4] at h1
  rw [c5] at h2
  have c6 := mul_nonneg hκ0 h2
  rw [e3]
  clear_value τ N₀ L κ g
  linarith

/-- Tangential Hessian of the Hamiltonian at a point over a position where the condition holds. -/
private theorem tang_hess {μ c k₀ : ℝ} (hk : k₀ ≤ kk μ c) (s : Phase) (hs : ehLeftHamiltonian μ c s = 0)
    (hN0 : 0 < nF (2 * μ - 1) k₀ (Real.cosh (s 0)) (Real.cos (s 1)))
    (hC : CritForm (2 * μ - 1) k₀ (Real.cosh (s 0)) (Real.cos (s 1))) (v : Phase) (hv : v ≠ 0)
    (ht : fderiv ℝ (ehLeftHamiltonian μ c) s v = 0) :
    0 < fderiv ℝ (fun x => fderiv ℝ (ehLeftHamiltonian μ c) x v) s v := by
  rw [fderiv_eh] at ht
  rw [hess_eh]
  rw [eh_eq] at hs
  unfold E1 at ht
  unfold E2
  have s1 : Real.sinh (2 * s 0) / 2 = Real.cosh (s 0) * Real.sinh (s 0) := by
    rw [Real.sinh_two_mul]; ring
  have s2 : Real.sin (2 * s 1) / 2 = Real.cos (s 1) * Real.sin (s 1) := by
    rw [Real.sin_two_mul]; ring
  rw [s1, s2]
  by_cases h : v 0 = 0 ∧ v 1 = 0
  · obtain ⟨h0, h1⟩ := h
    have h23 : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hv (funext fun i => by fin_cases i <;> simp [hh.1, hh.2, h0, h1])
    rw [h0, h1]
    have e : N2 (2 * μ - 1) (kk μ c) (Real.cosh (s 0)) (Real.cos (s 1)) (Real.sinh (s 0)) (Real.sin (s 1)) 0 0 = 0 := by
      unfold N2; ring
    rw [e]
    rcases h23 with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (v 3)]
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (v 2)]
  · refine tang_core hk ?_ (by linarith [Real.cosh_sq (s 0)]) (by linarith [Real.sin_sq_add_cos_sq (s 1)])
      hN0 hC (by linarith) (by linarith) (not_and_or.mp h)
    nlinarith [Real.one_le_cosh (s 0), Real.cos_sq_le_one (s 1)]

/-! ### The parameter -/


private theorem q0_pos {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : 0 < q0 h := by
  unfold q0
  nlinarith [mul_nonneg h0 h0, mul_le_mul h1 h1 h0 zero_le_one]

private theorem param (μ : ℝ) (h0 : 1 / 2 ≤ μ) (h1 : μ < 1) :
    ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ (2 * μ - 1) * q0 h = h * ww h := by
  have hc : ContinuousOn (fun h : ℝ => h * ww h - (2 * μ - 1) * q0 h) (Icc 0 1) := by
    unfold ww q0; fun_prop
  have := intermediate_value_Icc zero_le_one hc
  obtain ⟨h, hh, he⟩ := this (show (0 : ℝ) ∈ _ by unfold ww q0; norm_num; constructor <;> linarith)
  simp only at he
  refine ⟨h, hh.1, lt_of_le_of_ne hh.2 ?_, by linarith⟩
  rintro rfl
  unfold ww q0 at he; norm_num at he; linarith

private theorem tangent_line {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    p ^ 2 + 2 / p + (2 * p - 2 / p ^ 2) * (x - p) ≤ x ^ 2 + 2 / x := by
  have : x ^ 2 + 2 / x - (p ^ 2 + 2 / p + (2 * p - 2 / p ^ 2) * (x - p)) =
      (x - p) ^ 2 * (1 + 2 / (x * p ^ 2)) := by field_simp; ring
  have h2 : 0 ≤ (x - p) ^ 2 * (1 + 2 / (x * p ^ 2)) := by positivity
  linarith

/-- Every subcritical `c` exceeds the value attached to `h`. -/
private theorem kq_lt {μ c h : ℝ} (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1) (h0 : 0 ≤ h) (h1 : h < 1)
    (hm : (2 * μ - 1) * q0 h = h * ww h)
    (hval : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ -2 * firstCriticalValue μ + μ * (1 - μ) =
        (1 - μ) * (d ^ 2 + 2 / d) + μ * ((1 - d) ^ 2 + 2 / (1 - d)))
    (hc : belowFirstCriticalValue μ c) : kq h / q0 h < kk μ c := by
  obtain ⟨d, d0, d1, hd⟩ := hval
  unfold belowFirstCriticalValue at hc
  have hq := q0_pos h0 h1.le
  have hp : 0 < (1 - h) / 2 := by linarith
  have hp' : 0 < (1 + h) / 2 := by linarith
  have t1 := mul_le_mul_of_nonneg_left (tangent_line d0 hp) (by linarith : 0 ≤ 1 - μ)
  have t2 := mul_le_mul_of_nonneg_left (tangent_line (by linarith : 0 < 1 - d) hp') (by linarith : 0 ≤ μ)
  have hμe : μ = (q0 h + h * ww h) / (2 * q0 h) := by field_simp; linarith
  have h1' : 1 - h ≠ 0 := by linarith
  have h2' : 1 + h ≠ 0 := by linarith
  have key : (1 - μ) * (((1 - h) / 2) ^ 2 + 2 / ((1 - h) / 2) + (2 * ((1 - h) / 2) - 2 / ((1 - h) / 2) ^ 2) * (d - (1 - h) / 2))
      + μ * (((1 + h) / 2) ^ 2 + 2 / ((1 + h) / 2) + (2 * ((1 + h) / 2) - 2 / ((1 + h) / 2) ^ 2) * (1 - d - (1 + h) / 2))
      = 2 * (kq h / q0 h) - (1 - (2 * μ - 1) ^ 2) / 4 + μ * (1 - μ) := by
    rw [hμe]
    have hq' : q0 h ≠ 0 := hq.ne'
    field_simp
    unfold q0 ww kq
    ring
  unfold kk
  linarith

end

end BirkhoffGlobalSection.EHRed

namespace BirkhoffGlobalSection.EHBar

private noncomputable def g0 (t : ℝ) : ℝ := (3 / 2) * t ^ 10 + ((-45 / 2)) * t ^ 8 + (-6) * t ^ 7 + (237 / 2) * t ^ 6 + 60 * t ^ 5 + ((-543 / 2)) * t ^ 4 + (-102) * t ^ 3 + 174 * t ^ 2 + (-144) * t ^ 1 + 192 * t ^ 0

private theorem g0_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g0 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g0 t = 384 * (1 - t) ^ 1 * t ^ 13 + 4920 * (1 - t) ^ 2 * t ^ 12 + 28596 * (1 - t) ^ 3 * t ^ 11 + 99996 * (1 - t) ^ 4 * t ^ 10 + 235257 * (1 - t) ^ 5 * t ^ 9 + (788805 / 2) * (1 - t) ^ 6 * t ^ 8 + 486510 * (1 - t) ^ 7 * t ^ 7 + 448989 * (1 - t) ^ 8 * t ^ 6 + 311439 * (1 - t) ^ 9 * t ^ 5 + (322197 / 2) * (1 - t) ^ 10 * t ^ 4 + 60642 * (1 - t) ^ 11 * t ^ 3 + 15774 * (1 - t) ^ 12 * t ^ 2 + 2544 * (1 - t) ^ 13 * t ^ 1 + 192 * (1 - t) ^ 14 * t ^ 0 := by unfold g0; ring
  rw [this]; positivity

private noncomputable def g1 (t : ℝ) : ℝ := ((-1 / 16)) * t ^ 14 + (5 / 4) * t ^ 12 + (1 / 2) * t ^ 11 + ((-19 / 8)) * t ^ 10 + ((-15 / 2)) * t ^ 9 + ((-295 / 4)) * t ^ 8 + (15 / 2) * t ^ 7 + (8399 / 16) * t ^ 6 + (459 / 2) * t ^ 5 + (-1361) * t ^ 4 + (-494) * t ^ 3 + 991 * t ^ 2 + (-664) * t ^ 1 + 912 * t ^ 0

private theorem g1_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g1 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g1 t = 64 * (1 - t) ^ 0 * t ^ 14 + 2816 * (1 - t) ^ 1 * t ^ 13 + 30116 * (1 - t) ^ 2 * t ^ 12 + 162632 * (1 - t) ^ 3 * t ^ 11 + 544646 * (1 - t) ^ 4 * t ^ 10 + 1242949 * (1 - t) ^ 5 * t ^ 9 + 2034913 * (1 - t) ^ 6 * t ^ 8 + 2461561 * (1 - t) ^ 7 * t ^ 7 + (35752775 / 16) * (1 - t) ^ 8 * t ^ 6 + (3057067 / 2) * (1 - t) ^ 9 * t ^ 5 + 781619 * (1 - t) ^ 10 * t ^ 4 + 291574 * (1 - t) ^ 11 * t ^ 3 + 75351 * (1 - t) ^ 12 * t ^ 2 + 12104 * (1 - t) ^ 13 * t ^ 1 + 912 * (1 - t) ^ 14 * t ^ 0 := by unfold g1; ring
  rw [this]; positivity

private noncomputable def g2 (t : ℝ) : ℝ := ((-1 / 4)) * t ^ 14 + 5 * t ^ 12 + 2 * t ^ 11 + ((-193 / 8)) * t ^ 10 + (-30) * t ^ 9 + ((-605 / 8)) * t ^ 8 + (177 / 2) * t ^ 7 + (7587 / 8) * t ^ 6 + 333 * t ^ 5 + ((-22695 / 8)) * t ^ 4 + ((-1963 / 2)) * t ^ 3 + (4719 / 2) * t ^ 2 + (-1252) * t ^ 1 + 1752 * t ^ 0

private theorem g2_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g2 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g2 t = 288 * (1 - t) ^ 0 * t ^ 14 + 7920 * (1 - t) ^ 1 * t ^ 13 + 74694 * (1 - t) ^ 2 * t ^ 12 + 378645 * (1 - t) ^ 3 * t ^ 11 + 1217019 * (1 - t) ^ 4 * t ^ 10 + (10772001 / 4) * (1 - t) ^ 5 * t ^ 9 + (34391005 / 8) * (1 - t) ^ 6 * t ^ 8 + (10176999 / 2) * (1 - t) ^ 7 * t ^ 7 + 4532223 * (1 - t) ^ 8 * t ^ 6 + (12197583 / 4) * (1 - t) ^ 9 * t ^ 5 + (12302189 / 8) * (1 - t) ^ 10 * t ^ 4 + (1134809 / 2) * (1 - t) ^ 11 * t ^ 3 + (291031 / 2) * (1 - t) ^ 12 * t ^ 2 + 23276 * (1 - t) ^ 13 * t ^ 1 + 1752 * (1 - t) ^ 14 * t ^ 0 := by unfold g2; ring
  rw [this]; positivity

private noncomputable def g3 (t : ℝ) : ℝ := ((-25 / 64)) * t ^ 14 + (125 / 16) * t ^ 12 + (25 / 8) * t ^ 11 + ((-1447 / 32)) * t ^ 10 + ((-375 / 8)) * t ^ 9 + ((-85 / 16)) * t ^ 8 + (1371 / 8) * t ^ 7 + (57135 / 64) * t ^ 6 + (1515 / 8) * t ^ 5 + ((-24891 / 8)) * t ^ 4 + (-971) * t ^ 3 + (11527 / 4) * t ^ 2 + (-1114) * t ^ 1 + 1660 * t ^ 0

private theorem g3_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g3 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g3 t = 512 * (1 - t) ^ 0 * t ^ 14 + 11168 * (1 - t) ^ 1 * t ^ 13 + 95557 * (1 - t) ^ 2 * t ^ 12 + 457187 * (1 - t) ^ 3 * t ^ 11 + 1409789 * (1 - t) ^ 4 * t ^ 10 + 3016654 * (1 - t) ^ 5 * t ^ 9 + (37409605 / 8) * (1 - t) ^ 6 * t ^ 8 + (21552711 / 4) * (1 - t) ^ 7 * t ^ 7 + (299526303 / 64) * (1 - t) ^ 8 * t ^ 6 + (24611725 / 8) * (1 - t) ^ 9 * t ^ 5 + (12155673 / 8) * (1 - t) ^ 10 * t ^ 4 + 550958 * (1 - t) ^ 11 * t ^ 3 + (557839 / 4) * (1 - t) ^ 12 * t ^ 2 + 22126 * (1 - t) ^ 13 * t ^ 1 + 1660 * (1 - t) ^ 14 * t ^ 0 := by unfold g3; ring
  rw [this]; positivity

private noncomputable def g4 (t : ℝ) : ℝ := ((-5 / 16)) * t ^ 14 + (25 / 4) * t ^ 12 + (17 / 8) * t ^ 11 + ((-1253 / 32)) * t ^ 10 + ((-255 / 8)) * t ^ 9 + (1295 / 32) * t ^ 8 + (255 / 2) * t ^ 7 + (15287 / 32) * t ^ 6 + (153 / 8) * t ^ 5 + ((-61811 / 32)) * t ^ 4 + ((-3791 / 8)) * t ^ 3 + (15397 / 8) * t ^ 2 + (-455) * t ^ 1 + 774 * t ^ 0

private theorem g4_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g4 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g4 t = 440 * (1 - t) ^ 0 * t ^ 14 + 8320 * (1 - t) ^ 1 * t ^ 13 + (131585 / 2) * (1 - t) ^ 2 * t ^ 12 + (1192801 / 4) * (1 - t) ^ 3 * t ^ 11 + 880846 * (1 - t) ^ 4 * t ^ 10 + (29033993 / 16) * (1 - t) ^ 5 * t ^ 9 + (86823877 / 32) * (1 - t) ^ 6 * t ^ 8 + (12065435 / 4) * (1 - t) ^ 7 * t ^ 7 + (20215721 / 8) * (1 - t) ^ 8 * t ^ 6 + (25636489 / 16) * (1 - t) ^ 9 * t ^ 5 + (24464801 / 32) * (1 - t) ^ 10 * t ^ 4 + (2150941 / 8) * (1 - t) ^ 11 * t ^ 3 + (531549 / 8) * (1 - t) ^ 12 * t ^ 2 + 10381 * (1 - t) ^ 13 * t ^ 1 + 774 * (1 - t) ^ 14 * t ^ 0 := by unfold g4; ring
  rw [this]; positivity

private noncomputable def g5 (t : ℝ) : ℝ := ((-35 / 256)) * t ^ 14 + (175 / 64) * t ^ 12 + (17 / 32) * t ^ 11 + ((-2289 / 128)) * t ^ 10 + ((-255 / 32)) * t ^ 9 + (1855 / 64) * t ^ 8 + (1071 / 32) * t ^ 7 + (37149 / 256) * t ^ 6 + ((-357 / 32)) * t ^ 5 + (-665) * t ^ 4 + ((-731 / 8)) * t ^ 3 + (10899 / 16) * t ^ 2 + ((-131 / 2)) * t ^ 1 + 147 * t ^ 0

private theorem g5_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g5 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g5 t = 180 * (1 - t) ^ 0 * t ^ 14 + 3090 * (1 - t) ^ 1 * t ^ 13 + (91569 / 4) * (1 - t) ^ 2 * t ^ 12 + 98549 * (1 - t) ^ 3 * t ^ 11 + (1111997 / 4) * (1 - t) ^ 4 * t ^ 10 + (8756643 / 16) * (1 - t) ^ 5 * t ^ 9 + (12479749 / 16) * (1 - t) ^ 6 * t ^ 8 + (1644891 / 2) * (1 - t) ^ 7 * t ^ 7 + (166239525 / 256) * (1 - t) ^ 8 * t ^ 6 + (12340351 / 32) * (1 - t) ^ 9 * t ^ 5 + (686809 / 4) * (1 - t) ^ 10 * t ^ 4 + (451855 / 8) * (1 - t) ^ 11 * t ^ 3 + (211307 / 16) * (1 - t) ^ 12 * t ^ 2 + (3985 / 2) * (1 - t) ^ 13 * t ^ 1 + 147 * (1 - t) ^ 14 * t ^ 0 := by unfold g5; ring
  rw [this]; positivity

private noncomputable def g6 (t : ℝ) : ℝ := ((-7 / 256)) * t ^ 14 + (35 / 64) * t ^ 12 + ((-469 / 128)) * t ^ 10 + (455 / 64) * t ^ 8 + (5257 / 256) * t ^ 6 + ((-1645 / 16)) * t ^ 4 + (1645 / 16) * t ^ 2 + (7 / 2) * t ^ 0

private theorem g6_nn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ g6 t := by
  have r0 : 0 ≤ 1 - t := by linarith
  have : g6 t = 28 * (1 - t) ^ 0 * t ^ 14 + 448 * (1 - t) ^ 1 * t ^ 13 + (12551 / 4) * (1 - t) ^ 2 * t ^ 12 + (51331 / 4) * (1 - t) ^ 3 * t ^ 11 + (68691 / 2) * (1 - t) ^ 4 * t ^ 10 + (509747 / 8) * (1 - t) ^ 5 * t ^ 9 + (2704023 / 32) * (1 - t) ^ 6 * t ^ 8 + (2600521 / 32) * (1 - t) ^ 7 * t ^ 7 + (14539945 / 256) * (1 - t) ^ 8 * t ^ 6 + (228781 / 8) * (1 - t) ^ 9 * t ^ 5 + (162981 / 16) * (1 - t) ^ 10 * t ^ 4 + (10031 / 4) * (1 - t) ^ 11 * t ^ 3 + (6741 / 16) * (1 - t) ^ 12 * t ^ 2 + 49 * (1 - t) ^ 13 * t ^ 1 + (7 / 2) * (1 - t) ^ 14 * t ^ 0 := by unfold g6; ring
  rw [this]; positivity

set_option maxHeartbeats 4000000 in
/-- Sign of the critical position polynomial on the boundary curve of the region. -/
private theorem bar_poly (h t : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ f : ℝ, 0 ≤ f ∧ ∀ a b : ℝ, a = 1 + (1 - h) * (t ^ 2 * (5 - t ^ 2) / 4) → b = h + (1 - h) * t →
      16 * ((7 + 10 * h ^ 2 - h ^ 4) * (a + (a ^ 4 - b ^ 4) / 16) - h * (h ^ 4 - 2 * h ^ 2 + 17) * b
        - (h ^ 6 + 21 * h ^ 4 + 51 * h ^ 2 + 119) / 16 * (a ^ 2 - b ^ 2)
        + h * (h ^ 4 - 2 * h ^ 2 + 17) / 8 * (a ^ 3 * b - a * b ^ 3)) = -((1 - h) ^ 3 * t ^ 2 * f) := by
  have e0 : 0 ≤ 1 - h := by linarith
  have n0 := g0_nn t0 t1
  have n1 := g1_nn t0 t1
  have n2 := g2_nn t0 t1
  have n3 := g3_nn t0 t1
  have n4 := g4_nn t0 t1
  have n5 := g5_nn t0 t1
  have n6 := g6_nn t0 t1
  refine ⟨(1 - h) ^ 0 * h ^ 6 * g0 t + (1 - h) ^ 1 * h ^ 5 * g1 t + (1 - h) ^ 2 * h ^ 4 * g2 t + (1 - h) ^ 3 * h ^ 3 * g3 t + (1 - h) ^ 4 * h ^ 2 * g4 t + (1 - h) ^ 5 * h ^ 1 * g5 t + (1 - h) ^ 6 * h ^ 0 * g6 t, by positivity, ?_⟩
  rintro a b rfl rfl
  unfold g0 g1 g2 g3 g4 g5 g6
  ring

end BirkhoffGlobalSection.EHBar

/-!
# Confinement and assembly
-/

namespace BirkhoffGlobalSection.EHFin

open BirkhoffGlobalSection BirkhoffGlobalSection.EHDer BirkhoffGlobalSection.EHRed BirkhoffGlobalSection.EHForm Set

noncomputable section

private def Reg (h : ℝ) : Set Phase :=
  {s | |s 1| ≤ Real.pi / 2 ∧ h ≤ Real.cos (s 1) ∧
    4 * (1 - h) ^ 3 * (Real.cosh (s 0) - 1) ≤
      (Real.cos (s 1) - h) ^ 2 * (5 * (1 - h) ^ 2 - (Real.cos (s 1) - h) ^ 2)}

private theorem Reg.pos {h : ℝ} {s : Phase} (hs : s ∈ Reg h) : Pos h (Real.cosh (s 0)) (Real.cos (s 1)) :=
  ⟨Real.one_le_cosh _, hs.2.1, Real.cos_le_one _, hs.2.2⟩

private theorem reg_star {h : ℝ} (h1 : h < 1) : StarConvex ℝ 0 (Reg h) := by
  intro s hs α θ hα hθ hsum
  obtain ⟨a1, a2, a3⟩ := hs
  have hθ1 : θ ≤ 1 := by linarith
  have e : ∀ i, (α • (0 : Phase) + θ • s) i = θ * s i := fun i => by simp
  have hle : ∀ x : ℝ, |θ * x| ≤ |x| := fun x => by
    rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_of_le_one_left (abs_nonneg x) hθ1
  have hc : Real.cos (s 1) ≤ Real.cos (θ * s 1) := by
    rw [← Real.cos_abs (s 1), ← Real.cos_abs (θ * s 1)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (hle _)
  have hch : Real.cosh (θ * s 0) ≤ Real.cosh (s 0) := Real.cosh_le_cosh.mpr (hle _)
  have hc1 := Real.cos_le_one (θ * s 1)
  show |(α • (0 : Phase) + θ • s) 1| ≤ _ ∧ h ≤ Real.cos ((α • (0 : Phase) + θ • s) 1) ∧ _
  rw [e, e]
  refine ⟨(hle _).trans a1, a2.trans hc, ?_⟩
  have he : 0 < 1 - h := by linarith
  have k1 : 4 * (1 - h) ^ 3 * (Real.cosh (θ * s 0) - 1) ≤ 4 * (1 - h) ^ 3 * (Real.cosh (s 0) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine k1.trans (a3.trans ?_)
  set b := Real.cos (s 1)
  set b' := Real.cos (θ * s 1)
  have q1 : (b - h) ^ 2 ≤ (b' - h) ^ 2 := by nlinarith
  have q2 : (b' - h) ^ 2 ≤ (1 - h) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr q2),
    mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr (q1.trans q2)), mul_nonneg (sub_nonneg.mpr q1) (sq_nonneg (1 - h))]

/-- On the boundary curve of the region, `N` is negative above the critical value. -/
private theorem bar {μ h k a b : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (hm : (2 * μ - 1) * q0 h = h * ww h)
    (hk : kq h / q0 h < k) (hb : h ≤ b) (hb1 : b ≤ 1) (ha : 1 ≤ a)
    (heq : 4 * (1 - h) ^ 3 * (a - 1) = (b - h) ^ 2 * (5 * (1 - h) ^ 2 - (b - h) ^ 2)) :
    nF (2 * μ - 1) k a b < 0 := by
  have hq := q0_pos h0 h1.le
  have he : 0 < 1 - h := by linarith
  obtain ⟨f, hf, hid⟩ := EHBar.bar_poly h ((b - h) / (1 - h)) h0 h1 (div_nonneg (by linarith) he.le)
    ((div_le_one he).mpr (by linarith))
  have e1 : a = 1 + (1 - h) * (((b - h) / (1 - h)) ^ 2 * (5 - ((b - h) / (1 - h)) ^ 2) / 4) := by
    field_simp; linarith
  have e2 : b = h + (1 - h) * ((b - h) / (1 - h)) := by field_simp; ring
  have key := hid a b e1 e2
  have hD : 0 < a ^ 2 - b ^ 2 := by
    rcases hb1.lt_or_eq with h' | h'
    · nlinarith
    · subst h'
      have : 0 < a - 1 := by
        have h3 : 4 * (1 - h) ^ 3 * (a - 1) = 4 * (1 - h) ^ 3 * (1 - h) := by rw [heq]; ring
        have := mul_left_cancel₀ (by positivity) h3
        linarith
      nlinarith
  have hneg : 0 ≤ (1 - h) ^ 3 * ((b - h) / (1 - h)) ^ 2 * f := by positivity
  have h3 : q0 h * nF (2 * μ - 1) (kq h / q0 h) a b ≤ 0 := by
    have : 16 * (q0 h * nF (2 * μ - 1) (kq h / q0 h) a b) = -((1 - h) ^ 3 * ((b - h) / (1 - h)) ^ 2 * f) := by
      rw [← key]
      have e3 : q0 h * nF (2 * μ - 1) (kq h / q0 h) a b = q0 h * (a + (a ^ 4 - b ^ 4) / 16)
          - ((2 * μ - 1) * q0 h) * b - kq h / 2 * (a ^ 2 - b ^ 2)
          + ((2 * μ - 1) * q0 h) / 8 * (a ^ 3 * b - a * b ^ 3) := by
        unfold nF; field_simp; ring
      rw [e3, hm]; unfold q0 ww kq; ring
    linarith
  have h4 : nF (2 * μ - 1) (kq h / q0 h) a b ≤ 0 := by
    by_contra hh; push Not at hh; linarith [mul_pos hq hh]
  have e4 : nF (2 * μ - 1) k a b = nF (2 * μ - 1) (kq h / q0 h) a b
      - (k - kq h / q0 h) / 2 * (a ^ 2 - b ^ 2) := by unfold nF; ring
  rw [e4]
  have := mul_pos (by linarith : 0 < (k - kq h / q0 h) / 2) hD
  linarith

private theorem confine {μ c h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (hm : (2 * μ - 1) * q0 h = h * ww h)
    (hk : kq h / q0 h < kk μ c) : ehLeftEnergyComponent μ c ⊆ Reg h := by
  rcases (ehLeftEnergyComponent μ c).eq_empty_or_nonempty with he | hne
  · rw [he]; exact empty_subset _
  let O : Set Phase := {s | |s 1| < Real.pi / 2 ∧ h < Real.cos (s 1) ∧
    4 * (1 - h) ^ 3 * (Real.cosh (s 0) - 1) <
      (Real.cos (s 1) - h) ^ 2 * (5 * (1 - h) ^ 2 - (Real.cos (s 1) - h) ^ 2)}
  have k1 : Continuous fun s : Phase => |s 1| := by fun_prop
  have k2 : Continuous fun s : Phase => Real.cos (s 1) := by fun_prop
  have k3 : Continuous fun s : Phase => 4 * (1 - h) ^ 3 * (Real.cosh (s 0) - 1) := by fun_prop
  have k4 : Continuous fun s : Phase =>
      (Real.cos (s 1) - h) ^ 2 * (5 * (1 - h) ^ 2 - (Real.cos (s 1) - h) ^ 2) := by fun_prop
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt k1 continuous_const
    · exact isOpen_lt continuous_const k2
    · exact isOpen_lt k3 k4
  have hR : IsClosed (Reg h) := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_le k1 continuous_const
    · exact isClosed_le continuous_const k2
    · exact isClosed_le k3 k4
  have hOR : O ⊆ Reg h := fun s hs => ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩
  have hpre : IsPreconnected (ehLeftEnergyComponent μ c) := isPreconnected_connectedComponentIn
  have hbase : ehLeftCollisionPoint μ ∈ ehLeftEnergyComponent μ c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have he : 0 < 1 - h := by linarith
  refine (hpre.subset_of_closure_inter_subset hO ⟨_, hbase, ?_⟩ ?_).trans hOR
  · refine ⟨by simp [ehLeftCollisionPoint, Real.pi_pos], by simpa [ehLeftCollisionPoint] using h1, ?_⟩
    simp [ehLeftCollisionPoint]
    nlinarith [pow_pos he 2, pow_pos he 4]
  · rintro s ⟨hs, hsS⟩
    obtain ⟨a1, a2, a3⟩ := closure_minimal hOR hR hs
    have hG := connectedComponentIn_subset _ _ hsS
    have hG' : ehLeftHamiltonian μ c s = 0 := hG
    rw [eh_eq] at hG'
    have hN : 0 ≤ nF (2 * μ - 1) (kk μ c) (Real.cosh (s 0)) (Real.cos (s 1)) := by
      nlinarith [sq_nonneg (s 2 + Real.sin (2 * s 1) / 8), sq_nonneg (s 3 + Real.sinh (2 * s 0) / 8)]
    have b3 : 4 * (1 - h) ^ 3 * (Real.cosh (s 0) - 1) <
        (Real.cos (s 1) - h) ^ 2 * (5 * (1 - h) ^ 2 - (Real.cos (s 1) - h) ^ 2) := by
      refine lt_of_le_of_ne a3 fun h' => ?_
      exact absurd (bar h0 h1 hm hk a2 (Real.cos_le_one _) (Real.one_le_cosh _) h') (not_lt.mpr hN)
    have b2 : h < Real.cos (s 1) := by
      refine lt_of_le_of_ne a2 fun h' => ?_
      rw [← h'] at b3
      have := mul_nonneg (by positivity : 0 ≤ 4 * (1 - h) ^ 3) (sub_nonneg.mpr (Real.one_le_cosh (s 0)))
      simp at b3; linarith
    refine ⟨lt_of_le_of_ne a1 fun h' => ?_, b2, b3⟩
    have : Real.cos (s 1) = 0 := by rw [← Real.cos_abs, h', Real.cos_pi_div_two]
    linarith

private theorem final {μ c h : ℝ} (hμ1 : μ < 1) (h0 : 0 ≤ h) (h1 : h < 1)
    (hm : (2 * μ - 1) * q0 h = h * ww h) (hk : kq h / q0 h < kk μ c)
    (HC : ∀ a b : ℝ, Pos h a b → 0 < nF (2 * μ - 1) (kq h / q0 h) a b →
      CritForm (2 * μ - 1) (kq h / q0 h) a b) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y := by
  have hS := confine h0 h1 hm hk
  have hH : ∀ z ∈ Reg h, ehLeftHamiltonian μ c z = 0 → ∀ v : Phase, v ≠ 0 →
      fderiv ℝ (ehLeftHamiltonian μ c) z v = 0 →
      0 < fderiv ℝ (fun x => fderiv ℝ (ehLeftHamiltonian μ c) x v) z v := by
    intro z hz hz0 v hv ht
    have hN0 : 0 < nF (2 * μ - 1) (kq h / q0 h) (Real.cosh (z 0)) (Real.cos (z 1)) := by
      have hz1 := hz0
      rw [eh_eq] at hz1
      have hN : 0 ≤ nF (2 * μ - 1) (kk μ c) (Real.cosh (z 0)) (Real.cos (z 1)) := by
        nlinarith [sq_nonneg (z 2 + Real.sin (2 * z 1) / 8), sq_nonneg (z 3 + Real.sinh (2 * z 0) / 8)]
      have e4 : nF (2 * μ - 1) (kq h / q0 h) (Real.cosh (z 0)) (Real.cos (z 1)) =
          nF (2 * μ - 1) (kk μ c) (Real.cosh (z 0)) (Real.cos (z 1))
          + (kk μ c - kq h / q0 h) / 2 * (Real.cosh (z 0) ^ 2 - Real.cos (z 1) ^ 2) := by unfold nF; ring
      rw [e4]
      have c1 := Real.one_le_cosh (z 0)
      have c2 := Real.cos_le_one (z 1)
      have c3 : 0 ≤ Real.cos (z 1) := h0.trans hz.2.1
      have hκ : 0 < (kk μ c - kq h / q0 h) / 2 := by linarith
      by_cases hD : Real.cosh (z 0) = 1 ∧ Real.cos (z 1) = 1
      · rw [hD.1, hD.2]; unfold nF; norm_num; linarith
      · have : 0 < Real.cosh (z 0) ^ 2 - Real.cos (z 1) ^ 2 := by
          rcases not_and_or.mp hD with h' | h'
          · have := lt_of_le_of_ne c1 (Ne.symm h'); nlinarith
          · have := lt_of_le_of_ne c2 h'; nlinarith
        have := mul_pos hκ this
        linarith
    exact tang_hess hk.le z hz0 hN0 (HC _ _ (Reg.pos hz) hN0) v hv ht
  intro y hy
  have hne : (ehLeftEnergyComponent μ c).Nonempty := ⟨y, hy⟩
  have hbase : ehLeftCollisionPoint μ ∈ ehLeftEnergyComponent μ c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hz : ∀ z ∈ ehLeftEnergyComponent μ c, ehLeftHamiltonian μ c z = 0 := fun z hz' =>
    connectedComponentIn_subset {s : Phase | ehLeftHamiltonian μ c s = 0} (ehLeftCollisionPoint μ) hz'
  refine ⟨⟨fun s _ => (eh_contDiff μ c).contDiffAt, fun s hs v hv ht => ?_⟩, ?_⟩
  · rw [mem_singleton_iff] at hs
    subst hs
    exact hH _ (hS hy) (hz _ hy) v hv ht
  · refine radial_derivative_pos_of_tangential_hessian_pos (eh_contDiff μ c) (reg_star h1) ?_ hH isPreconnected_connectedComponentIn hS hz
      hbase ?_ y hy
    · simp [ehLeftHamiltonian]; linarith
    · intro t ht
      have hs := Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - μ))
      have e : ehLeftHamiltonian μ c (t • ehLeftCollisionPoint μ) =
          t ^ 2 * Real.sqrt (2 * (1 - μ)) ^ 2 / 2 - (1 - μ) := by
        simp [ehLeftHamiltonian, ehLeftCollisionPoint]; ring
      rw [e, hs]
      nlinarith [mul_pos (by linarith : 0 < 1 - μ) (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2)]

private theorem of_form (HC : ∀ h m k a b : ℝ, 0 ≤ h → h < 1 → m * q0 h = h * ww h → k * q0 h = kq h → Pos h a b →
      0 < nF m k a b → CritForm m k a b) (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y := by
  obtain ⟨h, h0, h1, hm⟩ := param μ hμ hμ1
  have hk := kq_lt hμ hμ1 h0 h1 hm (firstCriticalValue_eq_of_distance μ (by linarith) hμ1) hc
  exact final hμ1 h0 h1 hm hk fun a b hp hN =>
    HC h _ _ a b h0 h1 hm (by have := q0_pos h0 h1.le; field_simp) hp hN

end

end BirkhoffGlobalSection.EHFin

open BirkhoffGlobalSection

open EHForm

private theorem solution
    (HC : ∀ h m k a b : ℝ, 0 ≤ h → h < 1 → m * q0 h = h * ww h → k * q0 h = kq h → Pos h a b →
      0 < nF m k a b → CritForm m k a b)
    (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y :=
  BirkhoffGlobalSection.EHFin.of_form HC μ c hμ hμ1 hc

end

namespace BirkhoffGlobalSection

open EHForm

/-- If the inequalities `CritForm` hold at the critical level, then for `1/2 ≤ μ < 1` and every energy below the first
critical value the selected zero-level component of the elliptic-hyperbolic Hamiltonian is strictly convex and star-shaped
at each of its points. -/
theorem eh_left_strictly_convex_of_critical_form
    (HC : ∀ h m k a b : ℝ, 0 ≤ h → h < 1 → m * q0 h = h * ww h → k * q0 h = kq h → Pos h a b →
      0 < nF m k a b → CritForm m k a b)
    (μ c : ℝ) (hμ : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∀ y ∈ ehLeftEnergyComponent μ c, IsStrictlyConvexStarShapedAt (ehLeftHamiltonian μ c) y := by
  first
  | exact _root_.solution HC μ c hμ hμ1 hc
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
