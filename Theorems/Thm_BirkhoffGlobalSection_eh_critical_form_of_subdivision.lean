import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCriticalForm
import Definitions.Def_BirkhoffGlobalSection_EHCertificate
import Definitions.Def_BirkhoffGlobalSection_EHSubcritical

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

/-!
# From scaled polynomial inequalities to the condition at the critical level
-/

namespace BirkhoffGlobalSection.EHAlg

open BirkhoffGlobalSection.EHDer BirkhoffGlobalSection.EHForm

noncomputable section

/-- Positivity of a rank-one perturbation from its determinant and one diagonal entry. -/
private theorem form_pos {e n α β xx g1 g2 pA pB sh sn x y : ℝ} (he : 0 < e) (hn : 0 < n)
    (h1 : sh ^ 2 = e * g1) (h2 : sn ^ 2 = e * g2)
    (hM : 0 < 4 * n * α + g1 * pA ^ 2 ∨ 0 < 4 * n * β + g2 * pB ^ 2)
    (hD : 0 < 4 * n * (α * β - xx ^ 2 * (g1 * g2)) + α * g2 * pB ^ 2 + β * g1 * pA ^ 2
      - 2 * xx * pA * pB * (g1 * g2)) (hv : x ≠ 0 ∨ y ≠ 0) :
    0 < α * x ^ 2 + β * y ^ 2 + 2 * xx * (sh * sn / e) * x * y
      + (pA * sh * x + pB * sn * y) ^ 2 / (4 * e * n) := by
  set M1 := 4 * n * α + g1 * pA ^ 2 with hM1
  set M2 := 4 * n * β + g2 * pB ^ 2 with hM2
  set C := sh * sn / e * (4 * n * xx + pA * pB) with hC
  have hss : (sh * sn / e) ^ 2 = g1 * g2 := by
    rw [div_pow, mul_pow, h1, h2]; field_simp
  have hdet : M1 * M2 - C ^ 2 = 4 * n * (4 * n * (α * β - xx ^ 2 * (g1 * g2)) + α * g2 * pB ^ 2
      + β * g1 * pA ^ 2 - 2 * xx * pA * pB * (g1 * g2)) := by
    rw [hC, mul_pow, hss, hM1, hM2]; ring
  have hdet' : 0 < M1 * M2 - C ^ 2 := by rw [hdet]; positivity
  have key : α * x ^ 2 + β * y ^ 2 + 2 * xx * (sh * sn / e) * x * y
      + (pA * sh * x + pB * sn * y) ^ 2 / (4 * e * n) = (M1 * x ^ 2 + 2 * C * x * y + M2 * y ^ 2) / (4 * n) := by
    rw [hC, hM1, hM2]; field_simp
    linear_combination (pA ^ 2 * x ^ 2) * h1 + (pB ^ 2 * y ^ 2) * h2
  rw [key]
  refine div_pos ?_ (by positivity)
  have hM1p : 0 < M1 := by
    rcases hM with h | h
    · exact h
    · by_contra hh; push Not at hh
      nlinarith [mul_nonneg h.le (neg_nonneg.mpr hh), sq_nonneg C]
  have hM2p : 0 < M2 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hM1p.le (neg_nonneg.mpr hh), sq_nonneg C]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by simpa using hv
    have := mul_pos hM1p (pow_pos (abs_pos.mpr hx) 2)
    rw [sq_abs] at this; simpa using this
  · have h3 := pow_pos (abs_pos.mpr hy) 2
    rw [sq_abs] at h3
    have h4 : M1 * (M1 * x ^ 2 + 2 * C * x * y + M2 * y ^ 2) = (M1 * x + C * y) ^ 2 + (M1 * M2 - C ^ 2) * y ^ 2 := by
      ring
    have h5 : 0 < M1 * (M1 * x ^ 2 + 2 * C * x * y + M2 * y ^ 2) := by
      rw [h4]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet' h3)
    exact (mul_pos_iff_of_pos_left hM1p).mp h5

/-- The second form, `D T = D² (x² - y²) + (…)² + (…)²`. -/
private theorem second_form {a b sh sn P Q x y : ℝ} (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (h1 : sh ^ 2 = a ^ 2 - 1) (h2 : sn ^ 2 = 1 - b ^ 2)
    (hJ : 0 < (1 - 2 * sn ^ 2) * (1 + 2 * sh ^ 2) + 2 * (1 - 2 * sn ^ 2) * a * sh ^ 2 * P
      + 2 * (1 + 2 * sh ^ 2) * b * sn ^ 2 * Q + sh ^ 2 * P ^ 2 * (sh ^ 2 * (1 - 2 * sn ^ 2) - (sn ^ 2) ^ 2)
      + sn ^ 2 * Q ^ 2 * (sn ^ 2 * (1 + 2 * sh ^ 2) + (sh ^ 2) ^ 2) + 2 * a * b * sh ^ 2 * sn ^ 2 * P * Q) :
    0 ≤ (2 * a ^ 2 - 1) * x ^ 2 + (2 * b ^ 2 - 1) * y ^ 2 + (P * sh * x + Q * sn * y) ^ 2 * (a ^ 2 - b ^ 2)
      + 2 * (P * sh * x + Q * sn * y) * (a * sh * x + b * sn * y) := by
  set D := a ^ 2 - b ^ 2 with hD
  have hDe : D = sh ^ 2 + sn ^ 2 := by rw [hD, h1, h2]; ring
  have hD0 : 0 ≤ D := by rw [hDe]; positivity
  set W11 := (b * sn) ^ 2 + (a * sh + D * P * sh) ^ 2 + D ^ 2 with hW11
  set W22 := (a * sh) ^ 2 + (b * sn + D * Q * sn) ^ 2 - D ^ 2 with hW22
  set C := -(a * sh) * (b * sn) + (a * sh + D * P * sh) * (b * sn + D * Q * sn) with hC
  have a2 : a ^ 2 = 1 + sh ^ 2 := by linarith
  have b2 : b ^ 2 = 1 - sn ^ 2 := by linarith
  have key : D * ((2 * a ^ 2 - 1) * x ^ 2 + (2 * b ^ 2 - 1) * y ^ 2 + (P * sh * x + Q * sn * y) ^ 2 * D
      + 2 * (P * sh * x + Q * sn * y) * (a * sh * x + b * sn * y)) = W11 * x ^ 2 + 2 * C * x * y + W22 * y ^ 2 := by
    have e1 : D * (2 * a ^ 2 - 1) = (b * sn) ^ 2 + (a * sh) ^ 2 + D ^ 2 := by
      rw [hDe, mul_pow, mul_pow, a2, b2]; ring
    have e2 : D * (2 * b ^ 2 - 1) = (b * sn) ^ 2 + (a * sh) ^ 2 - D ^ 2 := by
      rw [hDe, mul_pow, mul_pow, a2, b2]; ring
    rw [hW11, hW22, hC]
    linear_combination (x ^ 2) * e1 + (y ^ 2) * e2
  have hdet : W11 * W22 - C ^ 2 = D ^ 2 * ((1 - 2 * sn ^ 2) * (1 + 2 * sh ^ 2) + 2 * (1 - 2 * sn ^ 2) * a * sh ^ 2 * P
      + 2 * (1 + 2 * sh ^ 2) * b * sn ^ 2 * Q + sh ^ 2 * P ^ 2 * (sh ^ 2 * (1 - 2 * sn ^ 2) - (sn ^ 2) ^ 2)
      + sn ^ 2 * Q ^ 2 * (sn ^ 2 * (1 + 2 * sh ^ 2) + (sh ^ 2) ^ 2) + 2 * a * b * sh ^ 2 * sn ^ 2 * P * Q) := by
    rw [hW11, hW22, hC, hDe]
    linear_combination (P ^ 2 * sh ^ 8 + 2 * P ^ 2 * sh ^ 6 * sn ^ 2 + P ^ 2 * sh ^ 4 * sn ^ 4 + 2 * P * a * sh ^ 6 + 2 * P * a * sh ^ 4 * sn ^ 2 + 2 * Q * b * sh ^ 4 * sn ^ 2 + 2 * Q * b * sh ^ 2 * sn ^ 4 + a ^ 2 * sh ^ 4 + 2 * b ^ 2 * sh ^ 2 * sn ^ 2 + sh ^ 6 + sh ^ 4) * a2 +
      (2 * P * a * sh ^ 4 * sn ^ 2 + 2 * P * a * sh ^ 2 * sn ^ 4 + Q ^ 2 * sh ^ 4 * sn ^ 4 + 2 * Q ^ 2 * sh ^ 2 * sn ^ 6 + Q ^ 2 * sn ^ 8 + 2 * Q * b * sh ^ 2 * sn ^ 4 + 2 * Q * b * sn ^ 6 + b ^ 2 * sn ^ 4 + 2 * sh ^ 4 * sn ^ 2 + 2 * sh ^ 2 * sn ^ 2 - sn ^ 6 + sn ^ 4) * b2
  rcases hD0.eq_or_lt with h0 | hDp
  · have hs1 : sh ^ 2 = 0 := by linarith [sq_nonneg sh, sq_nonneg sn]
    have hs2 : sn ^ 2 = 0 := by linarith [sq_nonneg sh, sq_nonneg sn]
    have hs1' : sh = 0 := by simpa using hs1
    have hs2' : sn = 0 := by simpa using hs2
    rw [a2, b2, hs1', hs2', ← h0]; ring_nf; positivity
  · have hW : 0 < W11 := by rw [hW11]; positivity
    have h3 : 0 < W11 * W22 - C ^ 2 := by rw [hdet]; exact mul_pos (by positivity) hJ
    have h4 : W11 * (W11 * x ^ 2 + 2 * C * x * y + W22 * y ^ 2) = (W11 * x + C * y) ^ 2 + (W11 * W22 - C ^ 2) * y ^ 2 := by
      ring
    have h5 : 0 ≤ W11 * (W11 * x ^ 2 + 2 * C * x * y + W22 * y ^ 2) := by
      rw [h4]; positivity
    have h6 := nonneg_of_mul_nonneg_right h5 hW
    rw [← key] at h6
    exact nonneg_of_mul_nonneg_right h6 hDp

private theorem crit_of_scaled {e q m k a b n pA pB V1 V2 X g1 g2 E1 E2 : ℝ} (he : 0 < e) (hq : 0 < q)
    (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ 1) (hn : 0 < n)
    (r0 : 16 * q * nF m k a b = e ^ 3 * n) (r1 : 16 * q * nFa m k a b = -(e ^ 2 * pA))
    (r2 : 16 * q * nFb m k a b = e ^ 2 * pB)
    (r3 : 16 * q * (nFaa m k a b * (a ^ 2 - 1) + nFa m k a b * a) = -(2 * e ^ 2 * V1))
    (r4 : 16 * q * (nFbb m k a b * (1 - b ^ 2) - nFb m k a b * b) = -(2 * e ^ 2 * V2))
    (r5 : 16 * q * nFab m a b = 2 * e * X) (hg1 : a ^ 2 - 1 = e * g1) (hg2 : 1 - b ^ 2 = e * g2)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE1' : 16 * a ^ 2 * (q * n * g1) ≤ E1 ^ 2)
    (hE2' : 16 * b ^ 2 * (q * n * g2) ≤ E2 ^ 2)
    (hM : 0 < 4 * n * (V1 - E1) + g1 * pA ^ 2 ∨ 0 < 4 * n * (V2 - E2) + g2 * pB ^ 2)
    (hD : 0 < 4 * n * ((V1 - E1) * (V2 - E2) - X ^ 2 * (g1 * g2)) + (V1 - E1) * g2 * pB ^ 2
      + (V2 - E2) * g1 * pA ^ 2 - 2 * X * pA * pB * (g1 * g2))
    (hJ : 0 < 4 * n ^ 2 * ((1 - 2 * (e * g2)) * (1 + 2 * (e * g1)))
      + 4 * n * ((1 - 2 * (e * g2)) * a * g1 * pA + (1 + 2 * (e * g1)) * b * g2 * pB)
      + g1 * pA ^ 2 * (g1 * (1 - 2 * (e * g2)) - e * g2 ^ 2) + g2 * pB ^ 2 * (g2 * (1 + 2 * (e * g1)) + e * g1 ^ 2)
      + 2 * a * b * (g1 * g2) * pA * pB) : CritForm m k a b := by
  intro sh sn x y hsh hsn hv
  have h1 : sh ^ 2 = e * g1 := by rw [hsh, hg1]
  have h2 : sn ^ 2 = e * g2 := by rw [hsn, hg2]
  set N := nF m k a b with hN
  have hNp : 0 < N := by
    have : 0 < 16 * q * N := by rw [r0]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  set L := nFa m k a b * sh * x - nFb m k a b * sn * y with hL
  have hLe : 16 * q * L = -(e ^ 2 * (pA * sh * x + pB * sn * y)) := by
    rw [hL]; linear_combination (sh * x) * r1 - (sn * y) * r2
  have hNe : N = e ^ 3 * n / (16 * q) := by rw [← r0]; field_simp
  have hLe' : L = -(e ^ 2 * (pA * sh * x + pB * sn * y)) / (16 * q) := by rw [← hLe]; field_simp
  have hLN : L / N = -((pA * sh * x + pB * sn * y) / (e * n)) := by
    rw [hLe', hNe]; field_simp
  constructor
  · have hf := form_pos (x := x) (y := y) he hn h1 h2 hM hD hv
    have hE : ∀ {z s g E : ℝ}, 0 ≤ E → s ^ 2 = e * g → 16 * z ^ 2 * (q * n * g) ≤ E ^ 2 →
        16 * q * (Real.sqrt N * |z * s|) ≤ e ^ 2 * E := by
      intro z s g E h0 hs hle
      refine le_of_sq_le_sq ?_ (by positivity)
      have e1 : (16 * q * (Real.sqrt N * |z * s|)) ^ 2 = 16 * q * (16 * q * N) * z ^ 2 * s ^ 2 := by
        rw [mul_pow, mul_pow (Real.sqrt N), Real.sq_sqrt hNp.le, sq_abs]; ring
      rw [e1, r0, hs]
      calc _ = e ^ 4 * (16 * z ^ 2 * (q * n * g)) := by ring
        _ ≤ e ^ 4 * E ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    have k1 := mul_le_mul_of_nonneg_right (hE hE1 h1 hE1') (sq_nonneg x)
    have k2 := mul_le_mul_of_nonneg_right (hE hE2 h2 hE2') (sq_nonneg y)
    have e2 : 16 * q * (-N2 m k a b sh sn x y / 2) =
        e ^ 2 * (V1 * x ^ 2 + V2 * y ^ 2 + 2 * X * (sh * sn / e) * x * y) := by
      have e3 : e ^ 2 * (2 * X * (sh * sn / e) * x * y) = 2 * e * X * (sh * sn * x * y) := by field_simp
      rw [mul_add, e3, ← r5]
      unfold N2; rw [hsh, hsn]
      linear_combination (-(x ^ 2) / 2) * r3 - (y ^ 2 / 2) * r4
    have e4 : 16 * q * (L ^ 2 / (4 * N)) = e ^ 2 * ((pA * sh * x + pB * sn * y) ^ 2 / (4 * e * n)) := by
      rw [hLe', hNe]; field_simp
    have h3 : 0 < 16 * q * (-N2 m k a b sh sn x y / 2 + L ^ 2 / (4 * N)
        - Real.sqrt N * (|a * sh| * x ^ 2 + |b * sn| * y ^ 2)) := by
      have h4 := mul_pos (pow_pos he 2) hf
      have e5 : 16 * q * (-N2 m k a b sh sn x y / 2 + L ^ 2 / (4 * N)
        - Real.sqrt N * (|a * sh| * x ^ 2 + |b * sn| * y ^ 2)) = 16 * q * (-N2 m k a b sh sn x y / 2)
        + 16 * q * (L ^ 2 / (4 * N)) - 16 * q * (Real.sqrt N * |a * sh|) * x ^ 2
        - 16 * q * (Real.sqrt N * |b * sn|) * y ^ 2 := by ring
      rw [e5, e2, e4]
      linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h3
  · have h3 := second_form (x := x) (y := y) (P := pA / (2 * e * n)) (Q := pB / (2 * e * n)) ha hb0 hb hsh hsn (by
      rw [h1, h2]
      have := div_pos hJ (by positivity : 0 < 4 * n ^ 2)
      refine this.trans_eq ?_
      field_simp; ring)
    have e6 : L / (2 * N) = -(pA / (2 * e * n) * sh * x + pB / (2 * e * n) * sn * y) := by
      rw [mul_comm 2 N, ← div_div, hLN]; field_simp
    have e7 : L / N = -(2 * (pA / (2 * e * n) * sh * x + pB / (2 * e * n) * sn * y)) := by
      rw [hLN]; field_simp
    rw [e6, e7]
    linarith

end

end BirkhoffGlobalSection.EHAlg

/-!
# Soundness of the fixed-point affine arithmetic
-/

namespace BirkhoffGlobalSection.EHCheck

namespace F3

/-- `A` represents `x` at the noise point `(d₁, d₂, d₃)`. -/
private def Rep (d1 d2 d3 : ℝ) (A : F3) (x : ℝ) : Prop :=
  |x * 16777216 - ((A.c : ℝ) + A.x * d1 + A.y * d2 + A.z * d3)| ≤ (A.e : ℝ)

private theorem na (z : Int) : ((Int.natAbs z : Nat) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

variable {d1 d2 d3 : ℝ}

private theorem rep_congr {A : F3} {x y : ℝ} (e : y = x) (h : Rep d1 d2 d3 A x) : Rep d1 d2 d3 A y := e ▸ h

private theorem rep_cst (n : Int) : Rep d1 d2 d3 (cst n) (n : ℝ) := by
  unfold Rep cst
  simp only [show Int.mul n 16777216 = n * 16777216 from rfl]
  push_cast; simp

private theorem rep_ac (n : Int) {A : F3} {x : ℝ} (hA : Rep d1 d2 d3 A x) : Rep d1 d2 d3 (ac n A) ((n : ℝ) + x) := by
  unfold Rep ac at *
  simp only [show Int.add (Int.mul n 16777216) A.c = n * 16777216 + A.c from rfl]
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2]

private theorem rep_add {A B : F3} {x y : ℝ} (hA : Rep d1 d2 d3 A x) (hB : Rep d1 d2 d3 B y) :
    Rep d1 d2 d3 (add A B) (x + y) := by
  unfold Rep add at *
  simp only [show ∀ a b : Int, Int.add a b = a + b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.add a b = a + b from fun _ _ => rfl]
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

private theorem rep_sub {A B : F3} {x y : ℝ} (hA : Rep d1 d2 d3 A x) (hB : Rep d1 d2 d3 B y) :
    Rep d1 d2 d3 (sub A B) (x - y) := by
  unfold Rep sub at *
  simp only [show ∀ a b : Int, Int.sub a b = a - b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.add a b = a + b from fun _ _ => rfl]
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

private theorem rep_isc (n : Int) {A : F3} {x : ℝ} (hA : Rep d1 d2 d3 A x) :
    Rep d1 d2 d3 (isc n A) ((n : ℝ) * x) := by
  unfold Rep isc at *
  simp only [show ∀ a b : Int, Int.mul a b = a * b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.mul a b = a * b from fun _ _ => rfl]
  push_cast; rw [na]
  have := mul_le_mul_of_nonneg_left hA (abs_nonneg (n : ℝ))
  rw [← abs_mul] at this
  rw [show (n : ℝ) * x * 16777216 - ((n : ℝ) * A.c + n * A.x * d1 + n * A.y * d2 + n * A.z * d3) =
    n * (x * 16777216 - (A.c + A.x * d1 + A.y * d2 + A.z * d3)) by ring]
  exact this

private theorem dv_eq (z : Int) : dv z = z / 16777216 := by
  unfold dv
  rw [show Int.shiftRight z 24 = z >>> (24 : ℕ) from rfl]
  rw [Int.shiftRight_eq_div_pow]; norm_num

private theorem fl (z : Int) : |(z : ℝ) / 16777216 - ((dv z : Int) : ℝ)| ≤ 1 := by
  rw [dv_eq]
  have a1 := Int.ediv_mul_le z (show (16777216 : Int) ≠ 0 by norm_num)
  have a2 := Int.lt_ediv_add_one_mul_self z (show (0 : Int) < 16777216 by norm_num)
  have b1 : ((z / 16777216 : Int) : ℝ) * 16777216 ≤ z := by exact_mod_cast a1
  have b2 : (z : ℝ) < (((z / 16777216 : Int) : ℝ) + 1) * 16777216 := by exact_mod_cast a2
  rw [abs_le]; constructor <;> linarith

private theorem lin_le (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (h3 : |d3| ≤ 1) {A : F3} {x : ℝ}
    (hA : Rep d1 d2 d3 A x) : |x * 16777216 - A.c| ≤ (rad A : ℝ) := by
  unfold rad
  simp only [show ∀ a b : Nat, Nat.add a b = a + b from fun _ _ => rfl]
  push_cast; rw [na, na, na]
  have k : ∀ (n : Int) {d : ℝ}, |d| ≤ 1 → |(n : ℝ) * d| ≤ |(n : ℝ)| := fun n d h => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  have a1 := k A.x h1
  have a2 := k A.y h2
  have a3 := k A.z h3
  unfold Rep at hA
  rw [abs_le] at *
  constructor <;> linarith [hA.1, hA.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

private theorem rep_mul (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (h3 : |d3| ≤ 1) {A B : F3} {x y : ℝ}
    (hA : Rep d1 d2 d3 A x) (hB : Rep d1 d2 d3 B y) : Rep d1 d2 d3 (mul A B) (x * y) := by
  have rA := lin_le h1 h2 h3 hA
  have rB := lin_le h1 h2 h3 hB
  have k1 := fl (A.c * B.c)
  have k2 := fl (A.c * B.x + B.c * A.x)
  have k3 := fl (A.c * B.y + B.c * A.y)
  have k4 := fl (A.c * B.z + B.c * A.z)
  unfold Rep mul at *
  simp only [show ∀ a b : Int, Int.mul a b = a * b from fun _ _ => rfl,
    show ∀ a b : Int, Int.add a b = a + b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.mul a b = a * b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.div a b = a / b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.add a b = a + b from fun _ _ => rfl]
  set E : Nat := A.c.natAbs * B.e + B.c.natAbs * A.e + rad A * rad B with hE
  have k5 : (E : ℝ) / 16777216 ≤ ((E / 16777216 : Nat) : ℝ) + 1 := by
    rw [div_le_iff₀ (by norm_num)]
    have := Nat.lt_div_mul_add (a := E) (show 0 < 16777216 by norm_num)
    have h' : (E : ℝ) < ((E / 16777216 : Nat) : ℝ) * 16777216 + 16777216 := by exact_mod_cast this
    linarith
  have main : |x * 16777216 * (y * 16777216) - (A.c * B.c + (A.c * B.x + B.c * A.x) * d1
      + (A.c * B.y + B.c * A.y) * d2 + (A.c * B.z + B.c * A.z) * d3)| ≤ (E : ℝ) := by
    have e : x * 16777216 * (y * 16777216) - ((A.c : ℝ) * B.c + (A.c * B.x + B.c * A.x) * d1
        + (A.c * B.y + B.c * A.y) * d2 + (A.c * B.z + B.c * A.z) * d3) =
        A.c * (y * 16777216 - (B.c + B.x * d1 + B.y * d2 + B.z * d3))
        + B.c * (x * 16777216 - (A.c + A.x * d1 + A.y * d2 + A.z * d3))
        + (x * 16777216 - A.c) * (y * 16777216 - B.c) := by ring
    rw [e, hE]; push_cast; rw [na, na]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul rA rB (abs_nonneg _) ((abs_nonneg _).trans rA)
  have g : ∀ (n : Int) {d : ℝ}, |d| ≤ 1 → |(n : ℝ) / 16777216 - ((dv n : Int) : ℝ)| ≤ 1 →
      |((n : ℝ) / 16777216 - ((dv n : Int) : ℝ)) * d| ≤ 1 := fun n d hd hn => by
    rw [abs_mul]; exact mul_le_one₀ hn (abs_nonneg _) hd
  have t2 := g _ h1 k2
  have t3 := g _ h2 k3
  have t4 := g _ h3 k4
  push_cast at k1 t2 t3 t4 ⊢
  have m1 := (abs_le.mp main).1
  have m2 := (abs_le.mp main).2
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

private theorem pos_sound (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (h3 : |d3| ≤ 1) {A : F3} {x : ℝ}
    (hA : Rep d1 d2 d3 A x) (h : pos A = true) : 0 < x := by
  have := (abs_le.mp (lin_le h1 h2 h3 hA)).1
  have h' : ((rad A : Nat) : Int) < A.c := by simpa [pos, ilt] using h
  have h'' : (rad A : ℝ) < A.c := by exact_mod_cast h'
  linarith

private theorem neg_sound (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (h3 : |d3| ≤ 1) {A : F3} {x : ℝ}
    (hA : Rep d1 d2 d3 A x) (h : neg A = true) : x < 0 := by
  have := (abs_le.mp (lin_le h1 h2 h3 hA)).2
  have h' : A.c + ((rad A : Nat) : Int) < 0 := by simpa [neg, ilt] using h
  have h'' : (A.c : ℝ) + (rad A : ℝ) < 0 := by exact_mod_cast h'
  linarith

private theorem nn_sound (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) (h3 : |d3| ≤ 1) {A : F3} {x : ℝ}
    (hA : Rep d1 d2 d3 A x) (h : nn A = true) : 0 ≤ x := by
  have := (abs_le.mp (lin_le h1 h2 h3 hA)).1
  have h' : ((rad A : Nat) : Int) ≤ A.c := by simpa [nn] using h
  have h'' : (rad A : ℝ) ≤ A.c := by exact_mod_cast h'
  linarith

/-- The multiplier pair `l`, `⌊S²/l⌋ + 1`. -/
private theorem lam_sound {l : Int} (h : ilt 0 l = true) : ∃ x k : ℝ, 0 < x ∧ 0 < k ∧ 1 ≤ x * k ∧
    Rep d1 d2 d3 (raw l) x ∧ Rep d1 d2 d3 (raw (inv l)) k := by
  have hl : 0 < l := by simpa [ilt] using h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hi : inv l = 281474976710656 / l + 1 := rfl
  have h2 := Int.lt_ediv_add_one_mul_self 281474976710656 hl
  rw [← hi] at h2
  have h3 : (281474976710656 : ℝ) < (inv l : ℝ) * l := by exact_mod_cast h2
  have h4 : (0 : ℝ) < inv l := by
    by_contra hh; push Not at hh; nlinarith
  refine ⟨l / 16777216, inv l / 16777216, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [div_mul_div_comm, le_div_iff₀ (by norm_num)]; linarith
  · unfold Rep raw; simp
  · unfold Rep raw; simp

end F3

end BirkhoffGlobalSection.EHCheck

namespace BirkhoffGlobalSection.EHCheck

open F3

private def nu1R (h t S : ℝ) : Prop :=
  ∀ h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub nu : ℝ,
    h2 = (h * h) →
    w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)) →
    r = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)) →
    q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))) →
    hp = (h + (1 : ℝ)) →
    hm = (h - (1 : ℝ)) →
    t2 = (t * t) →
    S2 = (S * S) →
    S3 = (S2 * S) →
    z = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)) →
    u7 = ((h2 * ((18 : ℝ) - h2)) + (31 : ℝ)) →
    Sh = (S * hp) →
    hw = (h2 * w) →
    mw = (hm * w) →
    mq = (hm * q0) →
    y5 = (hp * ((h2 * (((5 : ℝ) * h2) - (34 : ℝ))) + (77 : ℝ))) →
    y4 = ((h2 * ((h2 * (h2 - (4 : ℝ))) + (37 : ℝ))) + (14 : ℝ)) →
    nu0 = (hp * (z - ((2 : ℝ) * (Sh * r)))) →
    nua = (((2 : ℝ) * (((3 : ℝ) * (Sh * w)) - u7)) + (t2 * (((2 : ℝ) * (S * (((3 : ℝ) * (S * w)) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))) →
    nub = (((mq - (S2 * y5)) - ((6 : ℝ) * (S * hw))) + (t2 * (((2 : ℝ) * (S3 * y4)) - (t2 * (S2 * (S2 * mq)))))) →
    nu = (nu0 + (t * ((h * nua) + (t * nub)))) →
    nu < 0

set_option maxHeartbeats 2000000 in
private theorem nu1_sound {d1 d2 d3 : ℝ} (hd1 : |d1| ≤ 1) (hd2 : |d2| ≤ 1) (hd3 : |d3| ≤ 1) {Fh Ft FS : F3} {h t S : ℝ}
    (r_h : Rep d1 d2 d3 Fh h)
    (r_t : Rep d1 d2 d3 Ft t)
    (r_S : Rep d1 d2 d3 FS S)
    (hok : nu1 Fh Ft FS = true) : nu1R h t S := by
  unfold nu1R
  intro h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub nu e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_nu
  unfold nu1 at hok
  extract_lets Fh2 Fw Fr Fq0 Fhp Fhm Ft2 FS2 FS3 Fz Fu7 FSh Fhw Fmw Fmq Fy5 Fy4 Fnu0 Fnua Fnub Fnu at hok
  have r_h2 : Rep d1 d2 d3 Fh2 h2 := rep_congr (by rw [e_h2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_h r_h)
  have r_w : Rep d1 d2 d3 Fw w := rep_congr (by rw [e_w]; (try push_cast); (try ring)) (rep_ac 17 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-2) r_h2)))
  have r_r : Rep d1 d2 d3 Fr r := rep_congr (by rw [e_r]; (try push_cast); (try ring)) (rep_ac 49 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-2) r_h2)))
  have r_q0 : Rep d1 d2 d3 Fq0 q0 := rep_congr (by rw [e_q0]; (try push_cast); (try ring)) (rep_ac 7 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 10 (rep_isc (-1) r_h2))))
  have r_hp : Rep d1 d2 d3 Fhp hp := rep_congr (by rw [e_hp]; (try push_cast); (try ring)) (rep_ac 1 r_h)
  have r_hm : Rep d1 d2 d3 Fhm hm := rep_congr (by rw [e_hm]; (try push_cast); (try ring)) (rep_ac (-1) r_h)
  have r_t2 : Rep d1 d2 d3 Ft2 t2 := rep_congr (by rw [e_t2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_t r_t)
  have r_S2 : Rep d1 d2 d3 FS2 S2 := rep_congr (by rw [e_S2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S r_S)
  have r_S3 : Rep d1 d2 d3 FS3 S3 := rep_congr (by rw [e_S3]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S2 r_S)
  have r_z : Rep d1 d2 d3 Fz z := rep_congr (by rw [e_z]; (try push_cast); (try ring)) (rep_ac 119 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 26 (rep_isc (-1) r_h2))))
  have r_u7 : Rep d1 d2 d3 Fu7 u7 := rep_congr (by rw [e_u7]; (try push_cast); (try ring)) (rep_ac 31 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 18 (rep_isc (-1) r_h2))))
  have r_Sh : Rep d1 d2 d3 FSh Sh := rep_congr (by rw [e_Sh]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S r_hp)
  have r_hw : Rep d1 d2 d3 Fhw hw := rep_congr (by rw [e_hw]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_h2 r_w)
  have r_mw : Rep d1 d2 d3 Fmw mw := rep_congr (by rw [e_mw]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hm r_w)
  have r_mq : Rep d1 d2 d3 Fmq mq := rep_congr (by rw [e_mq]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hm r_q0)
  have r_y5 : Rep d1 d2 d3 Fy5 y5 := rep_congr (by rw [e_y5]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hp (rep_ac 77 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-34) (rep_isc 5 r_h2)))))
  have r_y4 : Rep d1 d2 d3 Fy4 y4 := rep_congr (by rw [e_y4]; (try push_cast); (try ring)) (rep_ac 14 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 37 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-4) r_h2)))))
  have r_nu0 : Rep d1 d2 d3 Fnu0 nu0 := rep_congr (by rw [e_nu0]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hp (rep_sub r_z (rep_isc 2 (rep_mul hd1 hd2 hd3 r_Sh r_r))))
  have r_nua : Rep d1 d2 d3 Fnua nua := rep_congr (by rw [e_nua]; (try push_cast); (try ring)) (rep_add (rep_isc 2 (rep_sub (rep_isc 3 (rep_mul hd1 hd2 hd3 r_Sh r_w)) r_u7)) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 2 (rep_mul hd1 hd2 hd3 r_S (rep_add (rep_isc 3 (rep_mul hd1 hd2 hd3 r_S r_w)) r_mw))) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 r_mw))))))
  have r_nub : Rep d1 d2 d3 Fnub nub := rep_congr (by rw [e_nub]; (try push_cast); (try ring)) (rep_add (rep_sub (rep_sub r_mq (rep_mul hd1 hd2 hd3 r_S2 r_y5)) (rep_isc 6 (rep_mul hd1 hd2 hd3 r_S r_hw))) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 2 (rep_mul hd1 hd2 hd3 r_S3 r_y4)) (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S2 (rep_mul hd1 hd2 hd3 r_S2 r_mq))))))
  have r_nu : Rep d1 d2 d3 Fnu nu := rep_congr (by rw [e_nu]; (try push_cast); (try ring)) (rep_add r_nu0 (rep_mul hd1 hd2 hd3 r_t (rep_add (rep_mul hd1 hd2 hd3 r_h r_nua) (rep_mul hd1 hd2 hd3 r_t r_nub))))
  exact neg_sound hd1 hd2 hd3 r_nu hok

private def nu2R (u W E : ℝ) : Prop :=
  ∀ u2 B e Q0 Q1 R0 R1 nu0 nu1 nu : ℝ,
    u2 = (u * u) →
    B = (W * u2) →
    e = (E * u2) →
    Q0 = (384 : ℝ) →
    Q1 = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-2 : ℝ)) + (2 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-1 : ℝ)) + ((u * (10 : ℝ)) + (-8 : ℝ)))) + ((u * (6 : ℝ)) + (-7 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (-16 : ℝ)) + (10 : ℝ)))) + ((u * (-30 : ℝ)) + (30 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (8 : ℝ)) + (-8 : ℝ)))) + ((u * (48 : ℝ)) + (-60 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-16 : ℝ)) + ((u * (-32 : ℝ)) + (8 : ℝ)))) + ((u * (-24 : ℝ)) + (104 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (32 : ℝ)) + (64 : ℝ)))) + ((u * (96 : ℝ)) + (-240 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))) →
    R0 = (64 : ℝ) →
    R1 = (((u * ((u * ((u * (-16 : ℝ)) + (-32 : ℝ))) + (336 : ℝ))) + (-256 : ℝ)) + (u * (E * ((e * ((e * ((e * ((u * ((u * ((u * (u + (-6 : ℝ))) + (13 : ℝ))) + (-12 : ℝ))) + (4 : ℝ))) + ((u * ((u * ((u * ((u * (-4 : ℝ)) + (22 : ℝ))) + (-42 : ℝ))) + (32 : ℝ))) + (-8 : ℝ)))) + (u * (u * ((u * ((u * (-4 : ℝ)) + (16 : ℝ))) + (-12 : ℝ)))))) + ((u * ((u * ((u * ((u * (16 : ℝ)) + (-40 : ℝ))) + (-56 : ℝ))) + (96 : ℝ))) + (-32 : ℝ)))))) →
    nu0 = ((288 : ℝ) - ((W * Q0) + (E * R0))) →
    nu1 = ((-96 : ℝ) - ((W * Q1) + (E * R1))) →
    nu = (nu0 + (u * nu1)) →
    nu < 0

set_option maxHeartbeats 2000000 in
private theorem nu2_sound {d1 d2 d3 : ℝ} (hd1 : |d1| ≤ 1) (hd2 : |d2| ≤ 1) (hd3 : |d3| ≤ 1) {Fu FW FE : F3} {u W E : ℝ}
    (r_u : Rep d1 d2 d3 Fu u)
    (r_W : Rep d1 d2 d3 FW W)
    (r_E : Rep d1 d2 d3 FE E)
    (hok : nu2 Fu FW FE = true) : nu2R u W E := by
  unfold nu2R
  intro u2 B e Q0 Q1 R0 R1 nu0 nu1 nu e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_nu0 e_nu1 e_nu
  unfold nu2 at hok
  extract_lets Fu2 FB Fe FQ0 FQ1 FR0 FR1 Fnu0 Fnu1 Fnu at hok
  have r_u2 : Rep d1 d2 d3 Fu2 u2 := rep_congr (by rw [e_u2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_u r_u)
  have r_B : Rep d1 d2 d3 FB B := rep_congr (by rw [e_B]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_W r_u2)
  have r_e : Rep d1 d2 d3 Fe e := rep_congr (by rw [e_e]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_E r_u2)
  have r_Q0 : Rep d1 d2 d3 FQ0 Q0 := rep_congr (by rw [e_Q0]; (try push_cast); (try ring)) (rep_cst 384)
  have r_Q1 : Rep d1 d2 d3 FQ1 Q1 := rep_congr (by rw [e_Q1]; (try push_cast); (try ring)) (rep_add (rep_ac (-192) (rep_isc 96 r_u)) (rep_mul hd1 hd2 hd3 r_u (rep_add (rep_mul hd1 hd2 hd3 r_W (rep_add (rep_isc (-96) r_B) (rep_ac 96 (rep_isc (-96) r_u)))) (rep_mul hd1 hd2 hd3 r_E (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_mul hd1 hd2 hd3 r_B (rep_ac 2 (rep_isc (-2) r_u)))) (rep_ac (-2) (rep_mul hd1 hd2 hd3 r_u (rep_ac 6 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-6) (rep_isc 2 r_u)))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-1) r_B) (rep_ac (-8) (rep_isc 10 r_u)))) (rep_ac (-7) (rep_isc 6 r_u)))) (rep_ac 4 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_mul hd1 hd2 hd3 r_u (rep_ac 24 (rep_isc (-10) r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 4 r_B) (rep_ac 10 (rep_isc (-16) r_u)))) (rep_ac 30 (rep_isc (-30) r_u)))) (rep_ac 16 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_isc 16 r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 4 r_B) (rep_ac (-8) (rep_isc 8 r_u)))) (rep_ac (-60) (rep_isc 48 r_u)))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 72 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-24) (rep_isc (-8) r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-16) r_B) (rep_ac 8 (rep_isc (-32) r_u)))) (rep_ac 104 (rep_isc (-24) r_u)))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 48 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-72) (rep_isc 32 r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 16 r_B) (rep_ac 64 (rep_isc 32 r_u)))) (rep_ac (-240) (rep_isc 96 r_u)))) (rep_ac (-128) (rep_mul hd1 hd2 hd3 r_u (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_isc (-32) r_u)))))))))))
  have r_R0 : Rep d1 d2 d3 FR0 R0 := rep_congr (by rw [e_R0]; (try push_cast); (try ring)) (rep_cst 64)
  have r_R1 : Rep d1 d2 d3 FR1 R1 := rep_congr (by rw [e_R1]; (try push_cast); (try ring)) (rep_add (rep_ac (-256) (rep_mul hd1 hd2 hd3 r_u (rep_ac 336 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-32) (rep_isc (-16) r_u)))))) (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_E (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_ac 4 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac 13 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-6) r_u)))))))) (rep_ac (-8) (rep_mul hd1 hd2 hd3 r_u (rep_ac 32 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-42) (rep_mul hd1 hd2 hd3 r_u (rep_ac 22 (rep_isc (-4) r_u)))))))))) (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac 16 (rep_isc (-4) r_u)))))))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-56) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-40) (rep_isc 16 r_u))))))))))))
  have r_nu0 : Rep d1 d2 d3 Fnu0 nu0 := rep_congr (by rw [e_nu0]; (try push_cast); (try ring)) (rep_ac 288 (rep_isc (-1) (rep_add (rep_mul hd1 hd2 hd3 r_W r_Q0) (rep_mul hd1 hd2 hd3 r_E r_R0))))
  have r_nu1 : Rep d1 d2 d3 Fnu1 nu1 := rep_congr (by rw [e_nu1]; (try push_cast); (try ring)) (rep_ac (-96) (rep_isc (-1) (rep_add (rep_mul hd1 hd2 hd3 r_W r_Q1) (rep_mul hd1 hd2 hd3 r_E r_R1))))
  have r_nu : Rep d1 d2 d3 Fnu nu := rep_congr (by rw [e_nu]; (try push_cast); (try ring)) (rep_add r_nu0 (rep_mul hd1 hd2 hd3 r_u r_nu1))
  exact neg_sound hd1 hd2 hd3 r_nu hok

private def cell1R (h t S l1 k1 l2 k2 : ℝ) : Prop :=
  ∀ h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub P0 va vb W0 wa wb pa pb p0 Q0 qa qb X nu V11 V22 p q g2 g q2 Sp m11 m22 c1 c2 c3 c4 c5 c6 tail a b e2 e1 Y F1 F2 M e s1 G tG s2 tq ab J F : ℝ,
    h2 = (h * h) →
    w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)) →
    r = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)) →
    q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))) →
    hp = (h + (1 : ℝ)) →
    hm = (h - (1 : ℝ)) →
    t2 = (t * t) →
    S2 = (S * S) →
    S3 = (S2 * S) →
    z = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)) →
    u7 = ((h2 * ((18 : ℝ) - h2)) + (31 : ℝ)) →
    Sh = (S * hp) →
    hw = (h2 * w) →
    mw = (hm * w) →
    mq = (hm * q0) →
    y5 = (hp * ((h2 * (((5 : ℝ) * h2) - (34 : ℝ))) + (77 : ℝ))) →
    y4 = ((h2 * ((h2 * (h2 - (4 : ℝ))) + (37 : ℝ))) + (14 : ℝ)) →
    nu0 = (hp * (z - ((2 : ℝ) * (Sh * r)))) →
    nua = (((2 : ℝ) * (((3 : ℝ) * (Sh * w)) - u7)) + (t2 * (((2 : ℝ) * (S * (((3 : ℝ) * (S * w)) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))) →
    nub = (((mq - (S2 * y5)) - ((6 : ℝ) * (S * hw))) + (t2 * (((2 : ℝ) * (S3 * y4)) - (t2 * (S2 * (S2 * mq)))))) →
    P0 = (hp * (hp * r)) →
    va = ((t2 * ((w * ((S * (((3 : ℝ) * h2) - (21 : ℝ))) - hm)) + (t2 * (((S * mw) * (((27 : ℝ) * S) + hm)) - ((9 : ℝ) * (t2 * (S3 * (hm * mw)))))))) - ((3 : ℝ) * (hp * w))) →
    vb = (((S * (hp * ((h2 * ((h2 * ((18 : ℝ) - h2)) - (153 : ℝ))) + (280 : ℝ)))) + ((3 : ℝ) * hw)) + (t2 * ((t2 * ((S3 * (hm * ((h2 * ((h2 * (((9 : ℝ) * h2) - (50 : ℝ))) + (473 : ℝ))) + (224 : ℝ)))) - ((8 : ℝ) * (t2 * (S2 * (S2 * (hm * mq))))))) - (S * ((S * ((h2 * ((h2 * (((25 : ℝ) * h2) - (138 : ℝ))) + (777 : ℝ))) + (56 : ℝ))) + ((3 : ℝ) * (h2 * mw))))))) →
    W0 = ((-1 : ℝ) * (hp * (hp * z))) →
    wa = (((3 : ℝ) * (hp * ((h2 * ((62 : ℝ) - ((3 : ℝ) * h2))) + (181 : ℝ)))) + (t2 * (((t2 * ((t2 * (S3 * (hm * mw))) - ((3 : ℝ) * ((S * mw) * (S + ((3 : ℝ) * hm)))))) - (S * ((h2 * ((h2 * (((27 : ℝ) * h2) - (63 : ℝ))) + (477 : ℝ))) - (153 : ℝ)))) - (hm * ((h2 * (((23 : ℝ) * h2) - (302 : ℝ))) - (377 : ℝ)))))) →
    wb = (((((9 : ℝ) * (Sh * hw)) + (h2 * ((h2 * (((23 : ℝ) * h2) - (390 : ℝ))) - (633 : ℝ)))) + (280 : ℝ)) + (t2 * (((((3 : ℝ) * (S2 * hw)) + ((27 : ℝ) * (S * (h2 * mw)))) - ((8 : ℝ) * (hm * mq))) - (t2 * (S3 * (h2 * mw)))))) →
    pa = ((t2 * (((6 : ℝ) * (t2 * (S2 * mw))) - ((2 : ℝ) * (((6 : ℝ) * (S * w)) + mw)))) - ((6 : ℝ) * (hp * w))) →
    pb = ((((2 : ℝ) * (S * y5)) + ((6 : ℝ) * hw)) + (t2 * (((4 : ℝ) * (t2 * (S3 * mq))) - ((6 : ℝ) * (S2 * y4))))) →
    p0 = ((2 : ℝ) * P0) →
    Q0 = ((2 : ℝ) * (hp * z)) →
    qa = (((6 : ℝ) * ((Sh * w) - u7)) + (t2 * (((6 : ℝ) * (S * ((S * w) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))) →
    qb = (((4 : ℝ) * mq) - ((12 : ℝ) * (S * hw))) →
    X = (((3 : ℝ) * w) * ((hp - ((2 : ℝ) * (t * h))) + (t2 * ((((2 : ℝ) * S) + hm) - (t2 * (S2 * hm)))))) →
    nu = (nu0 + (t * ((h * nua) + (t * nub)))) →
    V11 = (P0 + (t * ((h * va) + (t * vb)))) →
    V22 = (W0 + (t * ((h * wa) + (t * wb)))) →
    p = (p0 + (t * ((h * pa) + (t * pb)))) →
    q = (Q0 + (t * ((h * qa) + (t * qb)))) →
    g2 = (hp + (t * ((t * hm) - ((2 : ℝ) * h)))) →
    g = ((2 : ℝ) - (t2 * (S * hm))) →
    q2 = (q * q) →
    Sp = (S * (p * p)) →
    m11 = (((4 : ℝ) * (nu * V11)) + (g * Sp)) →
    m22 = (((4 : ℝ) * (nu * V22)) + (g2 * q2)) →
    c1 = ((4 : ℝ) * (V11 * V22)) →
    c2 = (((4 : ℝ) * (nu0 * V22)) + (g2 * q2)) →
    c3 = (((4 : ℝ) * (nu0 * P0)) + (g * Sp)) →
    c4 = (P0 * q2) →
    c5 = (P0 * (hp * (q + Q0))) →
    c6 = (((2 : ℝ) * S) * (W0 * (p + p0))) →
    tail = ((X * (S * (g * g2))) * (((2 : ℝ) * (p * q)) + ((4 : ℝ) * (t * (nu * (h * X)))))) →
    a = ((1 : ℝ) - (hm * (S * t2))) →
    b = (h - (t * hm)) →
    e2 = ((2 : ℝ) * ((l2 * (q0 * g2)) + (k2 * nu))) →
    e1 = ((2 : ℝ) * (a * ((l1 * (q0 * (S * g))) + (k1 * nu)))) →
    Y = (e2 * m11) →
    F1 = ((((((((c1 * nua) + (c2 * va)) + (c3 * wa)) - ((2 : ℝ) * c4)) + (c5 * qa)) + (c6 * pa)) - tail) - Y) →
    F2 = (((((((((c1 * nub) + (c2 * vb)) + (c3 * wb)) + (hm * c4)) + (c5 * qb)) - ((W0 * Sp) * (S * hm))) + (c6 * pb)) + (hm * Y)) - (e1 * (m22 - (((4 : ℝ) * (t * nu)) * (b * e2))))) →
    M = (m11 - ((4 : ℝ) * (nu * (t2 * e1)))) →
    e = ((1 : ℝ) - h) →
    s1 = ((1 : ℝ) - ((2 : ℝ) * (e * g2))) →
    G = (S * g) →
    tG = (t2 * G) →
    s2 = ((1 : ℝ) + ((2 : ℝ) * (e * tG))) →
    tq = (t * q) →
    ab = (a * b) →
    J = ((((((4 : ℝ) * ((t2 * (nu * nu)) * (s1 * s2))) + ((4 : ℝ) * (nu * (((s1 * (a * tG)) * p) + ((s2 * (b * g2)) * tq))))) + ((Sp * g) * ((tG * s1) - (e * (g2 * g2))))) + ((g2 * q2) * ((g2 * s2) + (e * (tG * tG))))) + ((2 : ℝ) * ((ab * (G * g2)) * (p * tq)))) →
    F = ((h * F1) + (t * F2)) →
    0 < M ∧ 0 < J ∧ 0 < F

set_option maxHeartbeats 2000000 in
private theorem cell1_sound {d1 d2 d3 : ℝ} (hd1 : |d1| ≤ 1) (hd2 : |d2| ≤ 1) (hd3 : |d3| ≤ 1) {Fh Ft FS Fl1 Fk1 Fl2 Fk2 : F3} {h t S l1 k1 l2 k2 : ℝ}
    (r_h : Rep d1 d2 d3 Fh h)
    (r_t : Rep d1 d2 d3 Ft t)
    (r_S : Rep d1 d2 d3 FS S)
    (r_l1 : Rep d1 d2 d3 Fl1 l1)
    (r_k1 : Rep d1 d2 d3 Fk1 k1)
    (r_l2 : Rep d1 d2 d3 Fl2 l2)
    (r_k2 : Rep d1 d2 d3 Fk2 k2)
    (h0 : 0 ≤ h) (t0 : 0 < t)
    (hok : cell1 Fh Ft FS Fl1 Fk1 Fl2 Fk2 = true) : cell1R h t S l1 k1 l2 k2 := by
  unfold cell1R
  intro h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub P0 va vb W0 wa wb pa pb p0 Q0 qa qb X nu V11 V22 p q g2 g q2 Sp m11 m22 c1 c2 c3 c4 c5 c6 tail a b e2 e1 Y F1 F2 M e s1 G tG s2 tq ab J F e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_P0 e_va e_vb e_W0 e_wa e_wb e_pa e_pb e_p0 e_Q0 e_qa e_qb e_X e_nu e_V11 e_V22 e_p e_q e_g2 e_g e_q2 e_Sp e_m11 e_m22 e_c1 e_c2 e_c3 e_c4 e_c5 e_c6 e_tail e_a e_b e_e2 e_e1 e_Y e_F1 e_F2 e_M e_e e_s1 e_G e_tG e_s2 e_tq e_ab e_J e_F
  unfold cell1 at hok
  extract_lets Fh2 Fw Fr Fq0 Fhp Fhm Ft2 FS2 FS3 Fz Fu7 FSh Fhw Fmw Fmq Fy5 Fy4 Fnu0 Fnua Fnub FP0 Fva Fvb FW0 Fwa Fwb Fpa Fpb Fp0 FQ0 Fqa Fqb FX Fnu FV11 FV22 Fp Fq Fg2 Fg Fq2 FSp Fm11 Fm22 Fc1 Fc2 Fc3 Fc4 Fc5 Fc6 Ftail Fa Fb Fe2 Fe1 FY FF1 FF2 FM Fe Fs1 FG FtG Fs2 Ftq Fab FJ FF at hok
  have r_h2 : Rep d1 d2 d3 Fh2 h2 := rep_congr (by rw [e_h2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_h r_h)
  have r_w : Rep d1 d2 d3 Fw w := rep_congr (by rw [e_w]; (try push_cast); (try ring)) (rep_ac 17 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-2) r_h2)))
  have r_r : Rep d1 d2 d3 Fr r := rep_congr (by rw [e_r]; (try push_cast); (try ring)) (rep_ac 49 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-2) r_h2)))
  have r_q0 : Rep d1 d2 d3 Fq0 q0 := rep_congr (by rw [e_q0]; (try push_cast); (try ring)) (rep_ac 7 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 10 (rep_isc (-1) r_h2))))
  have r_hp : Rep d1 d2 d3 Fhp hp := rep_congr (by rw [e_hp]; (try push_cast); (try ring)) (rep_ac 1 r_h)
  have r_hm : Rep d1 d2 d3 Fhm hm := rep_congr (by rw [e_hm]; (try push_cast); (try ring)) (rep_ac (-1) r_h)
  have r_t2 : Rep d1 d2 d3 Ft2 t2 := rep_congr (by rw [e_t2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_t r_t)
  have r_S2 : Rep d1 d2 d3 FS2 S2 := rep_congr (by rw [e_S2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S r_S)
  have r_S3 : Rep d1 d2 d3 FS3 S3 := rep_congr (by rw [e_S3]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S2 r_S)
  have r_z : Rep d1 d2 d3 Fz z := rep_congr (by rw [e_z]; (try push_cast); (try ring)) (rep_ac 119 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 26 (rep_isc (-1) r_h2))))
  have r_u7 : Rep d1 d2 d3 Fu7 u7 := rep_congr (by rw [e_u7]; (try push_cast); (try ring)) (rep_ac 31 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 18 (rep_isc (-1) r_h2))))
  have r_Sh : Rep d1 d2 d3 FSh Sh := rep_congr (by rw [e_Sh]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S r_hp)
  have r_hw : Rep d1 d2 d3 Fhw hw := rep_congr (by rw [e_hw]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_h2 r_w)
  have r_mw : Rep d1 d2 d3 Fmw mw := rep_congr (by rw [e_mw]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hm r_w)
  have r_mq : Rep d1 d2 d3 Fmq mq := rep_congr (by rw [e_mq]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hm r_q0)
  have r_y5 : Rep d1 d2 d3 Fy5 y5 := rep_congr (by rw [e_y5]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hp (rep_ac 77 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-34) (rep_isc 5 r_h2)))))
  have r_y4 : Rep d1 d2 d3 Fy4 y4 := rep_congr (by rw [e_y4]; (try push_cast); (try ring)) (rep_ac 14 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 37 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-4) r_h2)))))
  have r_nu0 : Rep d1 d2 d3 Fnu0 nu0 := rep_congr (by rw [e_nu0]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hp (rep_sub r_z (rep_isc 2 (rep_mul hd1 hd2 hd3 r_Sh r_r))))
  have r_nua : Rep d1 d2 d3 Fnua nua := rep_congr (by rw [e_nua]; (try push_cast); (try ring)) (rep_add (rep_isc 2 (rep_sub (rep_isc 3 (rep_mul hd1 hd2 hd3 r_Sh r_w)) r_u7)) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 2 (rep_mul hd1 hd2 hd3 r_S (rep_add (rep_isc 3 (rep_mul hd1 hd2 hd3 r_S r_w)) r_mw))) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 r_mw))))))
  have r_nub : Rep d1 d2 d3 Fnub nub := rep_congr (by rw [e_nub]; (try push_cast); (try ring)) (rep_add (rep_sub (rep_sub r_mq (rep_mul hd1 hd2 hd3 r_S2 r_y5)) (rep_isc 6 (rep_mul hd1 hd2 hd3 r_S r_hw))) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 2 (rep_mul hd1 hd2 hd3 r_S3 r_y4)) (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S2 (rep_mul hd1 hd2 hd3 r_S2 r_mq))))))
  have r_P0 : Rep d1 d2 d3 FP0 P0 := rep_congr (by rw [e_P0]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_hp (rep_mul hd1 hd2 hd3 r_hp r_r))
  have r_va : Rep d1 d2 d3 Fva va := rep_congr (by rw [e_va]; (try push_cast); (try ring)) (rep_sub (rep_mul hd1 hd2 hd3 r_t2 (rep_add (rep_mul hd1 hd2 hd3 r_w (rep_sub (rep_mul hd1 hd2 hd3 r_S (rep_ac (-21) (rep_isc 3 r_h2))) r_hm)) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_S r_mw) (rep_add (rep_isc 27 r_S) r_hm)) (rep_isc 9 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 (rep_mul hd1 hd2 hd3 r_hm r_mw)))))))) (rep_isc 3 (rep_mul hd1 hd2 hd3 r_hp r_w)))
  have r_vb : Rep d1 d2 d3 Fvb vb := rep_congr (by rw [e_vb]; (try push_cast); (try ring)) (rep_add (rep_add (rep_mul hd1 hd2 hd3 r_S (rep_mul hd1 hd2 hd3 r_hp (rep_ac 280 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-153) (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 18 (rep_isc (-1) r_h2)))))))) (rep_isc 3 r_hw)) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_mul hd1 hd2 hd3 r_S3 (rep_mul hd1 hd2 hd3 r_hm (rep_ac 224 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 473 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-50) (rep_isc 9 r_h2)))))))) (rep_isc 8 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S2 (rep_mul hd1 hd2 hd3 r_S2 (rep_mul hd1 hd2 hd3 r_hm r_mq))))))) (rep_mul hd1 hd2 hd3 r_S (rep_add (rep_mul hd1 hd2 hd3 r_S (rep_ac 56 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 777 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-138) (rep_isc 25 r_h2))))))) (rep_isc 3 (rep_mul hd1 hd2 hd3 r_h2 r_mw)))))))
  have r_W0 : Rep d1 d2 d3 FW0 W0 := rep_congr (by rw [e_W0]; (try push_cast); (try ring)) (rep_isc (-1) (rep_mul hd1 hd2 hd3 r_hp (rep_mul hd1 hd2 hd3 r_hp r_z)))
  have r_wa : Rep d1 d2 d3 Fwa wa := rep_congr (by rw [e_wa]; (try push_cast); (try ring)) (rep_add (rep_isc 3 (rep_mul hd1 hd2 hd3 r_hp (rep_ac 181 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 62 (rep_isc (-1) (rep_isc 3 r_h2))))))) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_sub (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 (rep_mul hd1 hd2 hd3 r_hm r_mw))) (rep_isc 3 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_S r_mw) (rep_add r_S (rep_isc 3 r_hm)))))) (rep_mul hd1 hd2 hd3 r_S (rep_ac (-153) (rep_mul hd1 hd2 hd3 r_h2 (rep_ac 477 (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-63) (rep_isc 27 r_h2)))))))) (rep_mul hd1 hd2 hd3 r_hm (rep_ac (-377) (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-302) (rep_isc 23 r_h2))))))))
  have r_wb : Rep d1 d2 d3 Fwb wb := rep_congr (by rw [e_wb]; (try push_cast); (try ring)) (rep_add (rep_ac 280 (rep_add (rep_isc 9 (rep_mul hd1 hd2 hd3 r_Sh r_hw)) (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-633) (rep_mul hd1 hd2 hd3 r_h2 (rep_ac (-390) (rep_isc 23 r_h2))))))) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_sub (rep_add (rep_isc 3 (rep_mul hd1 hd2 hd3 r_S2 r_hw)) (rep_isc 27 (rep_mul hd1 hd2 hd3 r_S (rep_mul hd1 hd2 hd3 r_h2 r_mw)))) (rep_isc 8 (rep_mul hd1 hd2 hd3 r_hm r_mq))) (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 (rep_mul hd1 hd2 hd3 r_h2 r_mw))))))
  have r_pa : Rep d1 d2 d3 Fpa pa := rep_congr (by rw [e_pa]; (try push_cast); (try ring)) (rep_sub (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 6 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S2 r_mw))) (rep_isc 2 (rep_add (rep_isc 6 (rep_mul hd1 hd2 hd3 r_S r_w)) r_mw)))) (rep_isc 6 (rep_mul hd1 hd2 hd3 r_hp r_w)))
  have r_pb : Rep d1 d2 d3 Fpb pb := rep_congr (by rw [e_pb]; (try push_cast); (try ring)) (rep_add (rep_add (rep_isc 2 (rep_mul hd1 hd2 hd3 r_S r_y5)) (rep_isc 6 r_hw)) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 4 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 r_mq))) (rep_isc 6 (rep_mul hd1 hd2 hd3 r_S2 r_y4)))))
  have r_p0 : Rep d1 d2 d3 Fp0 p0 := rep_congr (by rw [e_p0]; (try push_cast); (try ring)) (rep_isc 2 r_P0)
  have r_Q0 : Rep d1 d2 d3 FQ0 Q0 := rep_congr (by rw [e_Q0]; (try push_cast); (try ring)) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_hp r_z))
  have r_qa : Rep d1 d2 d3 Fqa qa := rep_congr (by rw [e_qa]; (try push_cast); (try ring)) (rep_add (rep_isc 6 (rep_sub (rep_mul hd1 hd2 hd3 r_Sh r_w) r_u7)) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_isc 6 (rep_mul hd1 hd2 hd3 r_S (rep_add (rep_mul hd1 hd2 hd3 r_S r_w) r_mw))) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S3 r_mw))))))
  have r_qb : Rep d1 d2 d3 Fqb qb := rep_congr (by rw [e_qb]; (try push_cast); (try ring)) (rep_sub (rep_isc 4 r_mq) (rep_isc 12 (rep_mul hd1 hd2 hd3 r_S r_hw)))
  have r_X : Rep d1 d2 d3 FX X := rep_congr (by rw [e_X]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 (rep_isc 3 r_w) (rep_add (rep_sub r_hp (rep_isc 2 (rep_mul hd1 hd2 hd3 r_t r_h))) (rep_mul hd1 hd2 hd3 r_t2 (rep_sub (rep_add (rep_isc 2 r_S) r_hm) (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S2 r_hm))))))
  have r_nu : Rep d1 d2 d3 Fnu nu := rep_congr (by rw [e_nu]; (try push_cast); (try ring)) (rep_add r_nu0 (rep_mul hd1 hd2 hd3 r_t (rep_add (rep_mul hd1 hd2 hd3 r_h r_nua) (rep_mul hd1 hd2 hd3 r_t r_nub))))
  have r_V11 : Rep d1 d2 d3 FV11 V11 := rep_congr (by rw [e_V11]; (try push_cast); (try ring)) (rep_add r_P0 (rep_mul hd1 hd2 hd3 r_t (rep_add (rep_mul hd1 hd2 hd3 r_h r_va) (rep_mul hd1 hd2 hd3 r_t r_vb))))
  have r_V22 : Rep d1 d2 d3 FV22 V22 := rep_congr (by rw [e_V22]; (try push_cast); (try ring)) (rep_add r_W0 (rep_mul hd1 hd2 hd3 r_t (rep_add (rep_mul hd1 hd2 hd3 r_h r_wa) (rep_mul hd1 hd2 hd3 r_t r_wb))))
  have r_p : Rep d1 d2 d3 Fp p := rep_congr (by rw [e_p]; (try push_cast); (try ring)) (rep_add r_p0 (rep_mul hd1 hd2 hd3 r_t (rep_add (rep_mul hd1 hd2 hd3 r_h r_pa) (rep_mul hd1 hd2 hd3 r_t r_pb))))
  have r_q : Rep d1 d2 d3 Fq q := rep_congr (by rw [e_q]; (try push_cast); (try ring)) (rep_add r_Q0 (rep_mul hd1 hd2 hd3 r_t (rep_add (rep_mul hd1 hd2 hd3 r_h r_qa) (rep_mul hd1 hd2 hd3 r_t r_qb))))
  have r_g2 : Rep d1 d2 d3 Fg2 g2 := rep_congr (by rw [e_g2]; (try push_cast); (try ring)) (rep_add r_hp (rep_mul hd1 hd2 hd3 r_t (rep_sub (rep_mul hd1 hd2 hd3 r_t r_hm) (rep_isc 2 r_h))))
  have r_g : Rep d1 d2 d3 Fg g := rep_congr (by rw [e_g]; (try push_cast); (try ring)) (rep_ac 2 (rep_isc (-1) (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_S r_hm))))
  have r_q2 : Rep d1 d2 d3 Fq2 q2 := rep_congr (by rw [e_q2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_q r_q)
  have r_Sp : Rep d1 d2 d3 FSp Sp := rep_congr (by rw [e_Sp]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S (rep_mul hd1 hd2 hd3 r_p r_p))
  have r_m11 : Rep d1 d2 d3 Fm11 m11 := rep_congr (by rw [e_m11]; (try push_cast); (try ring)) (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu r_V11)) (rep_mul hd1 hd2 hd3 r_g r_Sp))
  have r_m22 : Rep d1 d2 d3 Fm22 m22 := rep_congr (by rw [e_m22]; (try push_cast); (try ring)) (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu r_V22)) (rep_mul hd1 hd2 hd3 r_g2 r_q2))
  have r_c1 : Rep d1 d2 d3 Fc1 c1 := rep_congr (by rw [e_c1]; (try push_cast); (try ring)) (rep_isc 4 (rep_mul hd1 hd2 hd3 r_V11 r_V22))
  have r_c2 : Rep d1 d2 d3 Fc2 c2 := rep_congr (by rw [e_c2]; (try push_cast); (try ring)) (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu0 r_V22)) (rep_mul hd1 hd2 hd3 r_g2 r_q2))
  have r_c3 : Rep d1 d2 d3 Fc3 c3 := rep_congr (by rw [e_c3]; (try push_cast); (try ring)) (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu0 r_P0)) (rep_mul hd1 hd2 hd3 r_g r_Sp))
  have r_c4 : Rep d1 d2 d3 Fc4 c4 := rep_congr (by rw [e_c4]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_P0 r_q2)
  have r_c5 : Rep d1 d2 d3 Fc5 c5 := rep_congr (by rw [e_c5]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_P0 (rep_mul hd1 hd2 hd3 r_hp (rep_add r_q r_Q0)))
  have r_c6 : Rep d1 d2 d3 Fc6 c6 := rep_congr (by rw [e_c6]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 (rep_isc 2 r_S) (rep_mul hd1 hd2 hd3 r_W0 (rep_add r_p r_p0)))
  have r_tail : Rep d1 d2 d3 Ftail tail := rep_congr (by rw [e_tail]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_X (rep_mul hd1 hd2 hd3 r_S (rep_mul hd1 hd2 hd3 r_g r_g2))) (rep_add (rep_isc 2 (rep_mul hd1 hd2 hd3 r_p r_q)) (rep_isc 4 (rep_mul hd1 hd2 hd3 r_t (rep_mul hd1 hd2 hd3 r_nu (rep_mul hd1 hd2 hd3 r_h r_X))))))
  have r_a : Rep d1 d2 d3 Fa a := rep_congr (by rw [e_a]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc (-1) (rep_mul hd1 hd2 hd3 r_hm (rep_mul hd1 hd2 hd3 r_S r_t2))))
  have r_b : Rep d1 d2 d3 Fb b := rep_congr (by rw [e_b]; (try push_cast); (try ring)) (rep_sub r_h (rep_mul hd1 hd2 hd3 r_t r_hm))
  have r_e2 : Rep d1 d2 d3 Fe2 e2 := rep_congr (by rw [e_e2]; (try push_cast); (try ring)) (rep_isc 2 (rep_add (rep_mul hd1 hd2 hd3 r_l2 (rep_mul hd1 hd2 hd3 r_q0 r_g2)) (rep_mul hd1 hd2 hd3 r_k2 r_nu)))
  have r_e1 : Rep d1 d2 d3 Fe1 e1 := rep_congr (by rw [e_e1]; (try push_cast); (try ring)) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_a (rep_add (rep_mul hd1 hd2 hd3 r_l1 (rep_mul hd1 hd2 hd3 r_q0 (rep_mul hd1 hd2 hd3 r_S r_g))) (rep_mul hd1 hd2 hd3 r_k1 r_nu))))
  have r_Y : Rep d1 d2 d3 FY Y := rep_congr (by rw [e_Y]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_e2 r_m11)
  have r_F1 : Rep d1 d2 d3 FF1 F1 := rep_congr (by rw [e_F1]; (try push_cast); (try ring)) (rep_sub (rep_sub (rep_add (rep_add (rep_sub (rep_add (rep_add (rep_mul hd1 hd2 hd3 r_c1 r_nua) (rep_mul hd1 hd2 hd3 r_c2 r_va)) (rep_mul hd1 hd2 hd3 r_c3 r_wa)) (rep_isc 2 r_c4)) (rep_mul hd1 hd2 hd3 r_c5 r_qa)) (rep_mul hd1 hd2 hd3 r_c6 r_pa)) r_tail) r_Y)
  have r_F2 : Rep d1 d2 d3 FF2 F2 := rep_congr (by rw [e_F2]; (try push_cast); (try ring)) (rep_sub (rep_add (rep_add (rep_sub (rep_add (rep_add (rep_add (rep_add (rep_mul hd1 hd2 hd3 r_c1 r_nub) (rep_mul hd1 hd2 hd3 r_c2 r_vb)) (rep_mul hd1 hd2 hd3 r_c3 r_wb)) (rep_mul hd1 hd2 hd3 r_hm r_c4)) (rep_mul hd1 hd2 hd3 r_c5 r_qb)) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_W0 r_Sp) (rep_mul hd1 hd2 hd3 r_S r_hm))) (rep_mul hd1 hd2 hd3 r_c6 r_pb)) (rep_mul hd1 hd2 hd3 r_hm r_Y)) (rep_mul hd1 hd2 hd3 r_e1 (rep_sub r_m22 (rep_mul hd1 hd2 hd3 (rep_isc 4 (rep_mul hd1 hd2 hd3 r_t r_nu)) (rep_mul hd1 hd2 hd3 r_b r_e2)))))
  have r_M : Rep d1 d2 d3 FM M := rep_congr (by rw [e_M]; (try push_cast); (try ring)) (rep_sub r_m11 (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu (rep_mul hd1 hd2 hd3 r_t2 r_e1))))
  have r_e : Rep d1 d2 d3 Fe e := rep_congr (by rw [e_e]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc (-1) r_h))
  have r_s1 : Rep d1 d2 d3 Fs1 s1 := rep_congr (by rw [e_s1]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc (-1) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_e r_g2))))
  have r_G : Rep d1 d2 d3 FG G := rep_congr (by rw [e_G]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_S r_g)
  have r_tG : Rep d1 d2 d3 FtG tG := rep_congr (by rw [e_tG]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_t2 r_G)
  have r_s2 : Rep d1 d2 d3 Fs2 s2 := rep_congr (by rw [e_s2]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc 2 (rep_mul hd1 hd2 hd3 r_e r_tG)))
  have r_tq : Rep d1 d2 d3 Ftq tq := rep_congr (by rw [e_tq]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_t r_q)
  have r_ab : Rep d1 d2 d3 Fab ab := rep_congr (by rw [e_ab]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_a r_b)
  have r_J : Rep d1 d2 d3 FJ J := rep_congr (by rw [e_J]; (try push_cast); (try ring)) (rep_add (rep_add (rep_add (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_t2 (rep_mul hd1 hd2 hd3 r_nu r_nu)) (rep_mul hd1 hd2 hd3 r_s1 r_s2))) (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu (rep_add (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_s1 (rep_mul hd1 hd2 hd3 r_a r_tG)) r_p) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_s2 (rep_mul hd1 hd2 hd3 r_b r_g2)) r_tq))))) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_Sp r_g) (rep_sub (rep_mul hd1 hd2 hd3 r_tG r_s1) (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_g2 r_g2))))) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_g2 r_q2) (rep_add (rep_mul hd1 hd2 hd3 r_g2 r_s2) (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_tG r_tG))))) (rep_isc 2 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_ab (rep_mul hd1 hd2 hd3 r_G r_g2)) (rep_mul hd1 hd2 hd3 r_p r_tq))))
  have r_F : Rep d1 d2 d3 FF F := rep_congr (by rw [e_F]; (try push_cast); (try ring)) (rep_add (rep_mul hd1 hd2 hd3 r_h r_F1) (rep_mul hd1 hd2 hd3 r_t r_F2))
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨c1, c2⟩, c3⟩ := hok
  refine ⟨pos_sound hd1 hd2 hd3 r_M c1, pos_sound hd1 hd2 hd3 r_J c2, ?_⟩
  rcases c3 with ⟨c3, c4⟩ | c3
  · have q1 := pos_sound hd1 hd2 hd3 r_F1 c3
    have q2 := pos_sound hd1 hd2 hd3 r_F2 c4
    rw [e_F]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h0 q1.le) (mul_pos t0 q2)
  · exact pos_sound hd1 hd2 hd3 r_F c3

private def cell2R (u W E l1 k1 l2 k2 : ℝ) : Prop :=
  ∀ u2 B e Q0 Q1 R0 R1 qq1 qq Qu Ru nA21 nA2 gm1 gm nBB x a b g2 q0 nu0 nu1 nu p1 p v1 v w1 w Wg q2 p2 pq gW vw T m11 m22 e1 e2 F M1 M2 uW s1 s2 gp Wq J : ℝ,
    u2 = (u * u) →
    B = (W * u2) →
    e = (E * u2) →
    Q0 = (384 : ℝ) →
    Q1 = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-2 : ℝ)) + (2 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-1 : ℝ)) + ((u * (10 : ℝ)) + (-8 : ℝ)))) + ((u * (6 : ℝ)) + (-7 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (-16 : ℝ)) + (10 : ℝ)))) + ((u * (-30 : ℝ)) + (30 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (8 : ℝ)) + (-8 : ℝ)))) + ((u * (48 : ℝ)) + (-60 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-16 : ℝ)) + ((u * (-32 : ℝ)) + (8 : ℝ)))) + ((u * (-24 : ℝ)) + (104 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (32 : ℝ)) + (64 : ℝ)))) + ((u * (96 : ℝ)) + (-240 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))) →
    R0 = (64 : ℝ) →
    R1 = (((u * ((u * ((u * (-16 : ℝ)) + (-32 : ℝ))) + (336 : ℝ))) + (-256 : ℝ)) + (u * (E * ((e * ((e * ((e * ((u * ((u * ((u * (u + (-6 : ℝ))) + (13 : ℝ))) + (-12 : ℝ))) + (4 : ℝ))) + ((u * ((u * ((u * ((u * (-4 : ℝ)) + (22 : ℝ))) + (-42 : ℝ))) + (32 : ℝ))) + (-8 : ℝ)))) + (u * (u * ((u * ((u * (-4 : ℝ)) + (16 : ℝ))) + (-12 : ℝ)))))) + ((u * ((u * ((u * ((u * (16 : ℝ)) + (-40 : ℝ))) + (-56 : ℝ))) + (96 : ℝ))) + (-32 : ℝ)))))) →
    qq1 = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-288 : ℝ)) + ((u * (-192 : ℝ)) + (192 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-6 : ℝ)) + (6 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-4 : ℝ)) + ((u * (30 : ℝ)) + (-24 : ℝ)))) + ((u * (12 : ℝ)) + (-14 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (-48 : ℝ)) + (30 : ℝ)))) + ((u * (-60 : ℝ)) + (60 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (24 : ℝ)) + (-24 : ℝ)))) + ((u * (96 : ℝ)) + (-120 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-64 : ℝ)) + ((u * (-96 : ℝ)) + (24 : ℝ)))) + ((u * (-48 : ℝ)) + (208 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (64 : ℝ)) + ((u * (96 : ℝ)) + (192 : ℝ)))) + ((u * (192 : ℝ)) + (-480 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))) →
    qq = ((384 : ℝ) + (u * qq1)) →
    Qu = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (-2 : ℝ))) + ((u * ((u * (6 : ℝ)) + (-12 : ℝ))) + (6 : ℝ)))) + ((B * ((B * (10 : ℝ)) + (6 : ℝ))) + ((u * ((u * (-30 : ℝ)) + (48 : ℝ))) + (-18 : ℝ))))) + ((B * ((B * (-16 : ℝ)) + (-30 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-36 : ℝ))) + (-12 : ℝ))))) + ((B * ((B * (8 : ℝ)) + (48 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (-48 : ℝ))) + (72 : ℝ))))) + ((B * ((B * (-32 : ℝ)) + (-24 : ℝ))) + ((u * ((u * (96 : ℝ)) + (-144 : ℝ))) + (48 : ℝ))))) + ((B * ((B * (32 : ℝ)) + (96 : ℝ))) + ((u * (u * (-96 : ℝ))) + (96 : ℝ))))) + ((B * (-96 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))) →
    Ru = ((e * ((e * ((e * ((e * ((u * ((u * ((u * (4 : ℝ)) + (-18 : ℝ))) + (26 : ℝ))) + (-12 : ℝ))) + ((u * ((u * ((u * (-16 : ℝ)) + (66 : ℝ))) + (-84 : ℝ))) + (32 : ℝ)))) + (u * ((u * ((u * (-16 : ℝ)) + (48 : ℝ))) + (-24 : ℝ))))) + ((u * ((u * ((u * (64 : ℝ)) + (-120 : ℝ))) + (-112 : ℝ))) + (96 : ℝ)))) + ((u * ((u * ((u * (-64 : ℝ)) + (-96 : ℝ))) + (672 : ℝ))) + (-256 : ℝ))) →
    nA21 = ((-576 : ℝ) + (u * ((W * (-192 : ℝ)) + (E * ((e * ((e * ((e * ((e * ((e * (B * ((u * (-12 : ℝ)) + (12 : ℝ)))) + ((B * ((u * (60 : ℝ)) + (-48 : ℝ))) + ((u * ((u * (-12 : ℝ)) + (36 : ℝ))) + (-26 : ℝ))))) + ((B * ((u * (-96 : ℝ)) + (36 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-132 : ℝ))) + (84 : ℝ))))) + ((B * ((u * (48 : ℝ)) + (48 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-96 : ℝ))) + (24 : ℝ))))) + ((B * ((u * (-192 : ℝ)) + (144 : ℝ))) + ((u * ((u * (-192 : ℝ)) + (240 : ℝ))) + (112 : ℝ))))) + ((B * (u * (192 : ℝ))) + ((u * ((u * (192 : ℝ)) + (192 : ℝ))) + (-672 : ℝ)))))))) →
    nA2 = ((576 : ℝ) + (u * nA21)) →
    gm1 = ((-2 : ℝ) + (u * (E * ((u * (u + (-2 : ℝ))) + (1 : ℝ))))) →
    gm = ((2 : ℝ) + (u * gm1)) →
    nBB = ((e * ((e * ((e * ((e * ((e * ((e * (B * ((u * (12 : ℝ)) + (-12 : ℝ)))) + ((B * ((B * (12 : ℝ)) + ((u * (-60 : ℝ)) + (48 : ℝ)))) + ((u * (-12 : ℝ)) + (14 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + ((u * (96 : ℝ)) + (-60 : ℝ)))) + ((u * (60 : ℝ)) + (-60 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + ((u * (-48 : ℝ)) + (48 : ℝ)))) + ((u * (-96 : ℝ)) + (120 : ℝ))))) + ((B * ((B * (192 : ℝ)) + ((u * (192 : ℝ)) + (-48 : ℝ)))) + ((u * (48 : ℝ)) + (-208 : ℝ))))) + ((B * ((B * (-192 : ℝ)) + ((u * (-192 : ℝ)) + (-384 : ℝ)))) + ((u * (-192 : ℝ)) + (480 : ℝ))))) + ((B * (576 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))) →
    x = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (3 : ℝ))) + ((u * ((u * (-3 : ℝ)) + (6 : ℝ))) + (-3 : ℝ)))) + ((B * ((B * (-15 : ℝ)) + (-6 : ℝ))) + ((u * ((u * (15 : ℝ)) + (-24 : ℝ))) + (9 : ℝ))))) + ((B * ((B * (24 : ℝ)) + (30 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (18 : ℝ))) + (6 : ℝ))))) + ((B * ((B * (-12 : ℝ)) + (-48 : ℝ))) + ((u * ((u * (12 : ℝ)) + (24 : ℝ))) + (-36 : ℝ))))) + ((B * ((B * (48 : ℝ)) + (24 : ℝ))) + ((u * ((u * (-48 : ℝ)) + (72 : ℝ))) + (-24 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + (-96 : ℝ))) + ((u * (u * (48 : ℝ))) + (-48 : ℝ))))) + ((B * (96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) →
    a = ((e * ((u * (-1 : ℝ)) + (1 : ℝ))) + (1 : ℝ)) →
    b = ((1 : ℝ) - (e * B)) →
    g2 = ((2 : ℝ) - (e * B)) →
    q0 = ((e * ((e * ((e * ((e * (-1 : ℝ)) + (4 : ℝ))) + (4 : ℝ))) + (-16 : ℝ))) + (16 : ℝ)) →
    nu0 = ((288 : ℝ) - ((W * Q0) + (E * R0))) →
    nu1 = ((-96 : ℝ) - ((W * Q1) + (E * R1))) →
    nu = (nu0 + (u * nu1)) →
    p1 = ((-288 : ℝ) - ((W * Qu) + (E * Ru))) →
    p = ((576 : ℝ) + (u * p1)) →
    v1 = (((a * p) - (gm1 * nA2)) - ((2 : ℝ) * nA21)) →
    v = ((-1152 : ℝ) + (u * v1)) →
    w1 = (qq1 - (u * ((W * (g2 * nBB)) + (e * (W * qq))))) →
    w = ((384 : ℝ) + (u * w1)) →
    Wg = (W * g2) →
    q2 = (qq * qq) →
    p2 = (p * p) →
    pq = (p * qq) →
    gW = (gm * Wg) →
    vw = (v * w) →
    T = (((((((((2 : ℝ) * (vw * nu1)) + ((2 : ℝ) * ((nu0 * w) * v1))) - ((2304 : ℝ) * (nu0 * w1))) + ((Wg * q2) * v1)) - ((2304 : ℝ) * (W * ((qq + (384 : ℝ)) * qq1)))) + ((1152 : ℝ) * (((W * e) * (W * u)) * q2))) + ((gm * p2) * w1)) + ((384 : ℝ) * ((p2 * gm1) + ((2 : ℝ) * ((p + (576 : ℝ)) * p1))))) →
    m11 = (((2 : ℝ) * (nu * v)) + (gm * p2)) →
    m22 = (((2 : ℝ) * (nu * w)) + (Wg * q2)) →
    e1 = ((2 : ℝ) * (a * ((l1 * (q0 * gm)) + (k1 * nu)))) →
    e2 = ((2 : ℝ) * (b * ((l2 * (q0 * Wg)) + (k2 * nu)))) →
    F = ((((T - (gW * (((4 : ℝ) * (x * pq)) + ((8 : ℝ) * (u * (nu * (x * x))))))) - ((2 : ℝ) * (e1 * m22))) - ((2 : ℝ) * (u * (e2 * m11)))) + ((8 : ℝ) * (u2 * (nu * (e1 * e2))))) →
    M1 = (m11 - ((4 : ℝ) * (nu * (u * e1)))) →
    M2 = (m22 - ((4 : ℝ) * (nu * (u2 * e2)))) →
    uW = (u2 * Wg) →
    s1 = ((1 : ℝ) - ((2 : ℝ) * (e * uW))) →
    s2 = ((1 : ℝ) + ((2 : ℝ) * (e * gm))) →
    gp = (gm * p2) →
    Wq = (Wg * q2) →
    J = ((((((4 : ℝ) * ((u2 * (nu * nu)) * (s1 * s2))) + ((4 : ℝ) * (nu * (((s1 * (a * gm)) * (u * p)) + ((s2 * (b * uW)) * qq))))) + (gp * ((gm * s1) - (e * (uW * uW))))) + (Wq * ((uW * s2) + (e * (gm * gm))))) + ((2 : ℝ) * (((a * b) * gW) * (u * pq)))) →
    (0 < M1 ∨ 0 < M2) ∧ 0 < J ∧ (0 < F + 141557760 * E ∨ 0 < u * F + 56623104 * E)

set_option maxHeartbeats 2000000 in
private theorem cell2_sound {d1 d2 d3 : ℝ} (hd1 : |d1| ≤ 1) (hd2 : |d2| ≤ 1) (hd3 : |d3| ≤ 1) {Fu FW FE Fl1 Fk1 Fl2 Fk2 : F3} {u W E l1 k1 l2 k2 : ℝ}
    (r_u : Rep d1 d2 d3 Fu u)
    (r_W : Rep d1 d2 d3 FW W)
    (r_E : Rep d1 d2 d3 FE E)
    (r_l1 : Rep d1 d2 d3 Fl1 l1)
    (r_k1 : Rep d1 d2 d3 Fk1 k1)
    (r_l2 : Rep d1 d2 d3 Fl2 l2)
    (r_k2 : Rep d1 d2 d3 Fk2 k2)
    (hok : cell2 Fu FW FE Fl1 Fk1 Fl2 Fk2 = true) : cell2R u W E l1 k1 l2 k2 := by
  unfold cell2R
  intro u2 B e Q0 Q1 R0 R1 qq1 qq Qu Ru nA21 nA2 gm1 gm nBB x a b g2 q0 nu0 nu1 nu p1 p v1 v w1 w Wg q2 p2 pq gW vw T m11 m22 e1 e2 F M1 M2 uW s1 s2 gp Wq J e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_qq1 e_qq e_Qu e_Ru e_nA21 e_nA2 e_gm1 e_gm e_nBB e_x e_a e_b e_g2 e_q0 e_nu0 e_nu1 e_nu e_p1 e_p e_v1 e_v e_w1 e_w e_Wg e_q2 e_p2 e_pq e_gW e_vw e_T e_m11 e_m22 e_e1 e_e2 e_F e_M1 e_M2 e_uW e_s1 e_s2 e_gp e_Wq e_J
  unfold cell2 at hok
  extract_lets Fu2 FB Fe FQ0 FQ1 FR0 FR1 Fqq1 Fqq FQu FRu FnA21 FnA2 Fgm1 Fgm FnBB Fx Fa Fb Fg2 Fq0 Fnu0 Fnu1 Fnu Fp1 Fp Fv1 Fv Fw1 Fw FWg Fq2 Fp2 Fpq FgW Fvw FT Fm11 Fm22 Fe1 Fe2 FF FM1 FM2 FuW Fs1 Fs2 Fgp FWq FJ at hok
  have r_u2 : Rep d1 d2 d3 Fu2 u2 := rep_congr (by rw [e_u2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_u r_u)
  have r_B : Rep d1 d2 d3 FB B := rep_congr (by rw [e_B]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_W r_u2)
  have r_e : Rep d1 d2 d3 Fe e := rep_congr (by rw [e_e]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_E r_u2)
  have r_Q0 : Rep d1 d2 d3 FQ0 Q0 := rep_congr (by rw [e_Q0]; (try push_cast); (try ring)) (rep_cst 384)
  have r_Q1 : Rep d1 d2 d3 FQ1 Q1 := rep_congr (by rw [e_Q1]; (try push_cast); (try ring)) (rep_add (rep_ac (-192) (rep_isc 96 r_u)) (rep_mul hd1 hd2 hd3 r_u (rep_add (rep_mul hd1 hd2 hd3 r_W (rep_add (rep_isc (-96) r_B) (rep_ac 96 (rep_isc (-96) r_u)))) (rep_mul hd1 hd2 hd3 r_E (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_mul hd1 hd2 hd3 r_B (rep_ac 2 (rep_isc (-2) r_u)))) (rep_ac (-2) (rep_mul hd1 hd2 hd3 r_u (rep_ac 6 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-6) (rep_isc 2 r_u)))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-1) r_B) (rep_ac (-8) (rep_isc 10 r_u)))) (rep_ac (-7) (rep_isc 6 r_u)))) (rep_ac 4 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_mul hd1 hd2 hd3 r_u (rep_ac 24 (rep_isc (-10) r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 4 r_B) (rep_ac 10 (rep_isc (-16) r_u)))) (rep_ac 30 (rep_isc (-30) r_u)))) (rep_ac 16 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_isc 16 r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 4 r_B) (rep_ac (-8) (rep_isc 8 r_u)))) (rep_ac (-60) (rep_isc 48 r_u)))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 72 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-24) (rep_isc (-8) r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-16) r_B) (rep_ac 8 (rep_isc (-32) r_u)))) (rep_ac 104 (rep_isc (-24) r_u)))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 48 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-72) (rep_isc 32 r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 16 r_B) (rep_ac 64 (rep_isc 32 r_u)))) (rep_ac (-240) (rep_isc 96 r_u)))) (rep_ac (-128) (rep_mul hd1 hd2 hd3 r_u (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_isc (-32) r_u)))))))))))
  have r_R0 : Rep d1 d2 d3 FR0 R0 := rep_congr (by rw [e_R0]; (try push_cast); (try ring)) (rep_cst 64)
  have r_R1 : Rep d1 d2 d3 FR1 R1 := rep_congr (by rw [e_R1]; (try push_cast); (try ring)) (rep_add (rep_ac (-256) (rep_mul hd1 hd2 hd3 r_u (rep_ac 336 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-32) (rep_isc (-16) r_u)))))) (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_E (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_ac 4 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac 13 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-6) r_u)))))))) (rep_ac (-8) (rep_mul hd1 hd2 hd3 r_u (rep_ac 32 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-42) (rep_mul hd1 hd2 hd3 r_u (rep_ac 22 (rep_isc (-4) r_u)))))))))) (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac 16 (rep_isc (-4) r_u)))))))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-56) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-40) (rep_isc 16 r_u))))))))))))
  have r_qq1 : Rep d1 d2 d3 Fqq1 qq1 := rep_congr (by rw [e_qq1]; (try push_cast); (try ring)) (rep_add (rep_ac (-192) (rep_isc 96 r_u)) (rep_mul hd1 hd2 hd3 r_u (rep_add (rep_mul hd1 hd2 hd3 r_W (rep_add (rep_isc (-288) r_B) (rep_ac 192 (rep_isc (-192) r_u)))) (rep_mul hd1 hd2 hd3 r_E (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_mul hd1 hd2 hd3 r_B (rep_ac 6 (rep_isc (-6) r_u)))) (rep_ac (-2) (rep_mul hd1 hd2 hd3 r_u (rep_ac 6 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-6) (rep_isc 2 r_u)))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-4) r_B) (rep_ac (-24) (rep_isc 30 r_u)))) (rep_ac (-14) (rep_isc 12 r_u)))) (rep_ac 4 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_mul hd1 hd2 hd3 r_u (rep_ac 24 (rep_isc (-10) r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 16 r_B) (rep_ac 30 (rep_isc (-48) r_u)))) (rep_ac 60 (rep_isc (-60) r_u)))) (rep_ac 16 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_isc 16 r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 16 r_B) (rep_ac (-24) (rep_isc 24 r_u)))) (rep_ac (-120) (rep_isc 96 r_u)))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 72 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-24) (rep_isc (-8) r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-64) r_B) (rep_ac 24 (rep_isc (-96) r_u)))) (rep_ac 208 (rep_isc (-48) r_u)))) (rep_ac (-32) (rep_mul hd1 hd2 hd3 r_u (rep_ac 48 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-72) (rep_isc 32 r_u))))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 64 r_B) (rep_ac 192 (rep_isc 96 r_u)))) (rep_ac (-480) (rep_isc 192 r_u)))) (rep_ac (-128) (rep_mul hd1 hd2 hd3 r_u (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_isc (-32) r_u)))))))))))
  have r_qq : Rep d1 d2 d3 Fqq qq := rep_congr (by rw [e_qq]; (try push_cast); (try ring)) (rep_ac 384 (rep_mul hd1 hd2 hd3 r_u r_qq1))
  have r_Qu : Rep d1 d2 d3 FQu Qu := rep_congr (by rw [e_Qu]; (try push_cast); (try ring)) (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_isc (-2) r_B)) (rep_ac 6 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-12) (rep_isc 6 r_u)))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 6 (rep_isc 10 r_B))) (rep_ac (-18) (rep_mul hd1 hd2 hd3 r_u (rep_ac 48 (rep_isc (-30) r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac (-30) (rep_isc (-16) r_B))) (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-36) (rep_isc 48 r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 48 (rep_isc 8 r_B))) (rep_ac 72 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-48) (rep_isc (-24) r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac (-24) (rep_isc (-32) r_B))) (rep_ac 48 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-144) (rep_isc 96 r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 96 (rep_isc 32 r_B))) (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_isc (-96) r_u)))))) (rep_add (rep_isc (-96) r_B) (rep_ac (-192) (rep_isc 192 r_u))))
  have r_Ru : Rep d1 d2 d3 FRu Ru := rep_congr (by rw [e_Ru]; (try push_cast); (try ring)) (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_ac (-12) (rep_mul hd1 hd2 hd3 r_u (rep_ac 26 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-18) (rep_isc 4 r_u))))))) (rep_ac 32 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-84) (rep_mul hd1 hd2 hd3 r_u (rep_ac 66 (rep_isc (-16) r_u)))))))) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-24) (rep_mul hd1 hd2 hd3 r_u (rep_ac 48 (rep_isc (-16) r_u))))))) (rep_ac 96 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-112) (rep_mul hd1 hd2 hd3 r_u (rep_ac (-120) (rep_isc 64 r_u)))))))) (rep_ac (-256) (rep_mul hd1 hd2 hd3 r_u (rep_ac 672 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-96) (rep_isc (-64) r_u)))))))
  have r_nA21 : Rep d1 d2 d3 FnA21 nA21 := rep_congr (by rw [e_nA21]; (try push_cast); (try ring)) (rep_ac (-576) (rep_mul hd1 hd2 hd3 r_u (rep_add (rep_isc (-192) r_W) (rep_mul hd1 hd2 hd3 r_E (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_B (rep_ac 12 (rep_isc (-12) r_u)))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac (-48) (rep_isc 60 r_u))) (rep_ac (-26) (rep_mul hd1 hd2 hd3 r_u (rep_ac 36 (rep_isc (-12) r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 36 (rep_isc (-96) r_u))) (rep_ac 84 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-132) (rep_isc 48 r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 48 (rep_isc 48 r_u))) (rep_ac 24 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-96) (rep_isc 48 r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 144 (rep_isc (-192) r_u))) (rep_ac 112 (rep_mul hd1 hd2 hd3 r_u (rep_ac 240 (rep_isc (-192) r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_isc 192 r_u)) (rep_ac (-672) (rep_mul hd1 hd2 hd3 r_u (rep_ac 192 (rep_isc 192 r_u))))))))))
  have r_nA2 : Rep d1 d2 d3 FnA2 nA2 := rep_congr (by rw [e_nA2]; (try push_cast); (try ring)) (rep_ac 576 (rep_mul hd1 hd2 hd3 r_u r_nA21))
  have r_gm1 : Rep d1 d2 d3 Fgm1 gm1 := rep_congr (by rw [e_gm1]; (try push_cast); (try ring)) (rep_ac (-2) (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_E (rep_ac 1 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-2) r_u))))))
  have r_gm : Rep d1 d2 d3 Fgm gm := rep_congr (by rw [e_gm]; (try push_cast); (try ring)) (rep_ac 2 (rep_mul hd1 hd2 hd3 r_u r_gm1))
  have r_nBB : Rep d1 d2 d3 FnBB nBB := rep_congr (by rw [e_nBB]; (try push_cast); (try ring)) (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_B (rep_ac (-12) (rep_isc 12 r_u)))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 12 r_B) (rep_ac 48 (rep_isc (-60) r_u)))) (rep_ac 14 (rep_isc (-12) r_u))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-48) r_B) (rep_ac (-60) (rep_isc 96 r_u)))) (rep_ac (-60) (rep_isc 60 r_u))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-48) r_B) (rep_ac 48 (rep_isc (-48) r_u)))) (rep_ac 120 (rep_isc (-96) r_u))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc 192 r_B) (rep_ac (-48) (rep_isc 192 r_u)))) (rep_ac (-208) (rep_isc 48 r_u))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_add (rep_isc (-192) r_B) (rep_ac (-384) (rep_isc (-192) r_u)))) (rep_ac 480 (rep_isc (-192) r_u))))) (rep_add (rep_isc 576 r_B) (rep_ac (-192) (rep_isc 192 r_u))))
  have r_x : Rep d1 d2 d3 Fx x := rep_congr (by rw [e_x]; (try push_cast); (try ring)) (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_e (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_isc 3 r_B)) (rep_ac (-3) (rep_mul hd1 hd2 hd3 r_u (rep_ac 6 (rep_isc (-3) r_u)))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac (-6) (rep_isc (-15) r_B))) (rep_ac 9 (rep_mul hd1 hd2 hd3 r_u (rep_ac (-24) (rep_isc 15 r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 30 (rep_isc 24 r_B))) (rep_ac 6 (rep_mul hd1 hd2 hd3 r_u (rep_ac 18 (rep_isc (-24) r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac (-48) (rep_isc (-12) r_B))) (rep_ac (-36) (rep_mul hd1 hd2 hd3 r_u (rep_ac 24 (rep_isc 12 r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac 24 (rep_isc 48 r_B))) (rep_ac (-24) (rep_mul hd1 hd2 hd3 r_u (rep_ac 72 (rep_isc (-48) r_u))))))) (rep_add (rep_mul hd1 hd2 hd3 r_B (rep_ac (-96) (rep_isc (-48) r_B))) (rep_ac (-48) (rep_mul hd1 hd2 hd3 r_u (rep_isc 48 r_u)))))) (rep_add (rep_isc 96 r_B) (rep_ac 96 (rep_isc (-96) r_u))))
  have r_a : Rep d1 d2 d3 Fa a := rep_congr (by rw [e_a]; (try push_cast); (try ring)) (rep_ac 1 (rep_mul hd1 hd2 hd3 r_e (rep_ac 1 (rep_isc (-1) r_u))))
  have r_b : Rep d1 d2 d3 Fb b := rep_congr (by rw [e_b]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc (-1) (rep_mul hd1 hd2 hd3 r_e r_B)))
  have r_g2 : Rep d1 d2 d3 Fg2 g2 := rep_congr (by rw [e_g2]; (try push_cast); (try ring)) (rep_ac 2 (rep_isc (-1) (rep_mul hd1 hd2 hd3 r_e r_B)))
  have r_q0 : Rep d1 d2 d3 Fq0 q0 := rep_congr (by rw [e_q0]; (try push_cast); (try ring)) (rep_ac 16 (rep_mul hd1 hd2 hd3 r_e (rep_ac (-16) (rep_mul hd1 hd2 hd3 r_e (rep_ac 4 (rep_mul hd1 hd2 hd3 r_e (rep_ac 4 (rep_isc (-1) r_e))))))))
  have r_nu0 : Rep d1 d2 d3 Fnu0 nu0 := rep_congr (by rw [e_nu0]; (try push_cast); (try ring)) (rep_ac 288 (rep_isc (-1) (rep_add (rep_mul hd1 hd2 hd3 r_W r_Q0) (rep_mul hd1 hd2 hd3 r_E r_R0))))
  have r_nu1 : Rep d1 d2 d3 Fnu1 nu1 := rep_congr (by rw [e_nu1]; (try push_cast); (try ring)) (rep_ac (-96) (rep_isc (-1) (rep_add (rep_mul hd1 hd2 hd3 r_W r_Q1) (rep_mul hd1 hd2 hd3 r_E r_R1))))
  have r_nu : Rep d1 d2 d3 Fnu nu := rep_congr (by rw [e_nu]; (try push_cast); (try ring)) (rep_add r_nu0 (rep_mul hd1 hd2 hd3 r_u r_nu1))
  have r_p1 : Rep d1 d2 d3 Fp1 p1 := rep_congr (by rw [e_p1]; (try push_cast); (try ring)) (rep_ac (-288) (rep_isc (-1) (rep_add (rep_mul hd1 hd2 hd3 r_W r_Qu) (rep_mul hd1 hd2 hd3 r_E r_Ru))))
  have r_p : Rep d1 d2 d3 Fp p := rep_congr (by rw [e_p]; (try push_cast); (try ring)) (rep_ac 576 (rep_mul hd1 hd2 hd3 r_u r_p1))
  have r_v1 : Rep d1 d2 d3 Fv1 v1 := rep_congr (by rw [e_v1]; (try push_cast); (try ring)) (rep_sub (rep_sub (rep_mul hd1 hd2 hd3 r_a r_p) (rep_mul hd1 hd2 hd3 r_gm1 r_nA2)) (rep_isc 2 r_nA21))
  have r_v : Rep d1 d2 d3 Fv v := rep_congr (by rw [e_v]; (try push_cast); (try ring)) (rep_ac (-1152) (rep_mul hd1 hd2 hd3 r_u r_v1))
  have r_w1 : Rep d1 d2 d3 Fw1 w1 := rep_congr (by rw [e_w1]; (try push_cast); (try ring)) (rep_sub r_qq1 (rep_mul hd1 hd2 hd3 r_u (rep_add (rep_mul hd1 hd2 hd3 r_W (rep_mul hd1 hd2 hd3 r_g2 r_nBB)) (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_W r_qq)))))
  have r_w : Rep d1 d2 d3 Fw w := rep_congr (by rw [e_w]; (try push_cast); (try ring)) (rep_ac 384 (rep_mul hd1 hd2 hd3 r_u r_w1))
  have r_Wg : Rep d1 d2 d3 FWg Wg := rep_congr (by rw [e_Wg]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_W r_g2)
  have r_q2 : Rep d1 d2 d3 Fq2 q2 := rep_congr (by rw [e_q2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_qq r_qq)
  have r_p2 : Rep d1 d2 d3 Fp2 p2 := rep_congr (by rw [e_p2]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_p r_p)
  have r_pq : Rep d1 d2 d3 Fpq pq := rep_congr (by rw [e_pq]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_p r_qq)
  have r_gW : Rep d1 d2 d3 FgW gW := rep_congr (by rw [e_gW]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_gm r_Wg)
  have r_vw : Rep d1 d2 d3 Fvw vw := rep_congr (by rw [e_vw]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_v r_w)
  have r_T : Rep d1 d2 d3 FT T := rep_congr (by rw [e_T]; (try push_cast); (try ring)) (rep_add (rep_add (rep_add (rep_sub (rep_add (rep_sub (rep_add (rep_isc 2 (rep_mul hd1 hd2 hd3 r_vw r_nu1)) (rep_isc 2 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_nu0 r_w) r_v1))) (rep_isc 2304 (rep_mul hd1 hd2 hd3 r_nu0 r_w1))) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_Wg r_q2) r_v1)) (rep_isc 2304 (rep_mul hd1 hd2 hd3 r_W (rep_mul hd1 hd2 hd3 (rep_ac 384 r_qq) r_qq1)))) (rep_isc 1152 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_W r_e) (rep_mul hd1 hd2 hd3 r_W r_u)) r_q2))) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_gm r_p2) r_w1)) (rep_isc 384 (rep_add (rep_mul hd1 hd2 hd3 r_p2 r_gm1) (rep_isc 2 (rep_mul hd1 hd2 hd3 (rep_ac 576 r_p) r_p1)))))
  have r_m11 : Rep d1 d2 d3 Fm11 m11 := rep_congr (by rw [e_m11]; (try push_cast); (try ring)) (rep_add (rep_isc 2 (rep_mul hd1 hd2 hd3 r_nu r_v)) (rep_mul hd1 hd2 hd3 r_gm r_p2))
  have r_m22 : Rep d1 d2 d3 Fm22 m22 := rep_congr (by rw [e_m22]; (try push_cast); (try ring)) (rep_add (rep_isc 2 (rep_mul hd1 hd2 hd3 r_nu r_w)) (rep_mul hd1 hd2 hd3 r_Wg r_q2))
  have r_e1 : Rep d1 d2 d3 Fe1 e1 := rep_congr (by rw [e_e1]; (try push_cast); (try ring)) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_a (rep_add (rep_mul hd1 hd2 hd3 r_l1 (rep_mul hd1 hd2 hd3 r_q0 r_gm)) (rep_mul hd1 hd2 hd3 r_k1 r_nu))))
  have r_e2 : Rep d1 d2 d3 Fe2 e2 := rep_congr (by rw [e_e2]; (try push_cast); (try ring)) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_b (rep_add (rep_mul hd1 hd2 hd3 r_l2 (rep_mul hd1 hd2 hd3 r_q0 r_Wg)) (rep_mul hd1 hd2 hd3 r_k2 r_nu))))
  have r_F : Rep d1 d2 d3 FF F := rep_congr (by rw [e_F]; (try push_cast); (try ring)) (rep_add (rep_sub (rep_sub (rep_sub r_T (rep_mul hd1 hd2 hd3 r_gW (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 r_x r_pq)) (rep_isc 8 (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_nu (rep_mul hd1 hd2 hd3 r_x r_x))))))) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_e1 r_m22))) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_u (rep_mul hd1 hd2 hd3 r_e2 r_m11)))) (rep_isc 8 (rep_mul hd1 hd2 hd3 r_u2 (rep_mul hd1 hd2 hd3 r_nu (rep_mul hd1 hd2 hd3 r_e1 r_e2)))))
  have r_M1 : Rep d1 d2 d3 FM1 M1 := rep_congr (by rw [e_M1]; (try push_cast); (try ring)) (rep_sub r_m11 (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu (rep_mul hd1 hd2 hd3 r_u r_e1))))
  have r_M2 : Rep d1 d2 d3 FM2 M2 := rep_congr (by rw [e_M2]; (try push_cast); (try ring)) (rep_sub r_m22 (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu (rep_mul hd1 hd2 hd3 r_u2 r_e2))))
  have r_uW : Rep d1 d2 d3 FuW uW := rep_congr (by rw [e_uW]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_u2 r_Wg)
  have r_s1 : Rep d1 d2 d3 Fs1 s1 := rep_congr (by rw [e_s1]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc (-1) (rep_isc 2 (rep_mul hd1 hd2 hd3 r_e r_uW))))
  have r_s2 : Rep d1 d2 d3 Fs2 s2 := rep_congr (by rw [e_s2]; (try push_cast); (try ring)) (rep_ac 1 (rep_isc 2 (rep_mul hd1 hd2 hd3 r_e r_gm)))
  have r_gp : Rep d1 d2 d3 Fgp gp := rep_congr (by rw [e_gp]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_gm r_p2)
  have r_Wq : Rep d1 d2 d3 FWq Wq := rep_congr (by rw [e_Wq]; (try push_cast); (try ring)) (rep_mul hd1 hd2 hd3 r_Wg r_q2)
  have r_J : Rep d1 d2 d3 FJ J := rep_congr (by rw [e_J]; (try push_cast); (try ring)) (rep_add (rep_add (rep_add (rep_add (rep_isc 4 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_u2 (rep_mul hd1 hd2 hd3 r_nu r_nu)) (rep_mul hd1 hd2 hd3 r_s1 r_s2))) (rep_isc 4 (rep_mul hd1 hd2 hd3 r_nu (rep_add (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_s1 (rep_mul hd1 hd2 hd3 r_a r_gm)) (rep_mul hd1 hd2 hd3 r_u r_p)) (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_s2 (rep_mul hd1 hd2 hd3 r_b r_uW)) r_qq))))) (rep_mul hd1 hd2 hd3 r_gp (rep_sub (rep_mul hd1 hd2 hd3 r_gm r_s1) (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_uW r_uW))))) (rep_mul hd1 hd2 hd3 r_Wq (rep_add (rep_mul hd1 hd2 hd3 r_uW r_s2) (rep_mul hd1 hd2 hd3 r_e (rep_mul hd1 hd2 hd3 r_gm r_gm))))) (rep_isc 2 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 (rep_mul hd1 hd2 hd3 r_a r_b) r_gW) (rep_mul hd1 hd2 hd3 r_u r_pq))))
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨c1, c2, c3⟩ := hok
  refine ⟨c1.imp (pos_sound hd1 hd2 hd3 r_M1) (pos_sound hd1 hd2 hd3 r_M2), pos_sound hd1 hd2 hd3 r_J c2, ?_⟩
  refine c3.imp (fun c => ?_) (fun c => ?_)
  · have := pos_sound hd1 hd2 hd3 (rep_add r_F (rep_isc 141557760 r_E)) c
    simpa using this
  · have := pos_sound hd1 hd2 hd3 (rep_add (rep_mul hd1 hd2 hd3 r_u r_F) (rep_isc 56623104 r_E)) c
    simpa using this

end BirkhoffGlobalSection.EHCheck

namespace BirkhoffGlobalSection.EHCheck

open EHDer EHForm EHRed EHAlg

noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_r0 {h t S m k aa bb h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub nu : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t)
    (e_h2 : h2 = (h * h))
    (e_w : w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)))
    (e_r : r = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)))
    (e_q0 : q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_S2 : S2 = (S * S))
    (e_S3 : S3 = (S2 * S))
    (e_z : z = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)))
    (e_u7 : u7 = ((h2 * ((18 : ℝ) - h2)) + (31 : ℝ)))
    (e_Sh : Sh = (S * hp))
    (e_hw : hw = (h2 * w))
    (e_mw : mw = (hm * w))
    (e_mq : mq = (hm * q0))
    (e_y5 : y5 = (hp * ((h2 * (((5 : ℝ) * h2) - (34 : ℝ))) + (77 : ℝ))))
    (e_y4 : y4 = ((h2 * ((h2 * (h2 - (4 : ℝ))) + (37 : ℝ))) + (14 : ℝ)))
    (e_nu0 : nu0 = (hp * (z - ((2 : ℝ) * (Sh * r)))))
    (e_nua : nua = (((2 : ℝ) * (((3 : ℝ) * (Sh * w)) - u7)) + (t2 * (((2 : ℝ) * (S * (((3 : ℝ) * (S * w)) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))))
    (e_nub : nub = (((mq - (S2 * y5)) - ((6 : ℝ) * (S * hw))) + (t2 * (((2 : ℝ) * (S3 * y4)) - (t2 * (S2 * (S2 * mq)))))))
    (e_nu : nu = (nu0 + (t * ((h * nua) + (t * nub)))))
    : 16 * EHForm.q0 h * nF m k aa bb = (1 - h) ^ 3 * (t ^ 2 * nu) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst ea eb
  unfold EHForm.q0 nF
  subst e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_nu
  linear_combination (16 * (-(h + (1 - h) * t) + ((1 + (1 - h) * S * t ^ 2) ^ 3 * (h + (1 - h) * t) - (1 + (1 - h) * S * t ^ 2) * (h + (1 - h) * t) ^ 3) / 8)) * Hm + (-8 * ((1 + (1 - h) * S * t ^ 2) ^ 2 - (h + (1 - h) * t) ^ 2)) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_r1 {h t S m k aa bb h2 w r q0 hp hm t2 S2 S3 hw mw mq y5 y4 P0 pa pb p0 p : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t)
    (e_h2 : h2 = (h * h))
    (e_w : w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)))
    (e_r : r = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)))
    (e_q0 : q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_S2 : S2 = (S * S))
    (e_S3 : S3 = (S2 * S))
    (e_hw : hw = (h2 * w))
    (e_mw : mw = (hm * w))
    (e_mq : mq = (hm * q0))
    (e_y5 : y5 = (hp * ((h2 * (((5 : ℝ) * h2) - (34 : ℝ))) + (77 : ℝ))))
    (e_y4 : y4 = ((h2 * ((h2 * (h2 - (4 : ℝ))) + (37 : ℝ))) + (14 : ℝ)))
    (e_P0 : P0 = (hp * (hp * r)))
    (e_pa : pa = ((t2 * (((6 : ℝ) * (t2 * (S2 * mw))) - ((2 : ℝ) * (((6 : ℝ) * (S * w)) + mw)))) - ((6 : ℝ) * (hp * w))))
    (e_pb : pb = ((((2 : ℝ) * (S * y5)) + ((6 : ℝ) * hw)) + (t2 * (((4 : ℝ) * (t2 * (S3 * mq))) - ((6 : ℝ) * (S2 * y4))))))
    (e_p0 : p0 = ((2 : ℝ) * P0))
    (e_p : p = (p0 + (t * ((h * pa) + (t * pb)))))
    : 16 * EHForm.q0 h * nFa m k aa bb = -((1 - h) ^ 2 * (p)) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst ea eb
  unfold EHForm.q0 nFa
  subst e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_hw e_mw e_mq e_y5 e_y4 e_P0 e_pa e_pb e_p0 e_p
  linear_combination (2 * (3 * (1 + (1 - h) * S * t ^ 2) ^ 2 * (h + (1 - h) * t) - (h + (1 - h) * t) ^ 3)) * Hm + (-16 * (1 + (1 - h) * S * t ^ 2)) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_r2 {h t S m k aa bb h2 w q0 hp hm t2 S2 S3 z u7 Sh hw mw mq Q0 qa qb q : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t)
    (e_h2 : h2 = (h * h))
    (e_w : w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)))
    (e_q0 : q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_S2 : S2 = (S * S))
    (e_S3 : S3 = (S2 * S))
    (e_z : z = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)))
    (e_u7 : u7 = ((h2 * ((18 : ℝ) - h2)) + (31 : ℝ)))
    (e_Sh : Sh = (S * hp))
    (e_hw : hw = (h2 * w))
    (e_mw : mw = (hm * w))
    (e_mq : mq = (hm * q0))
    (e_Q0 : Q0 = ((2 : ℝ) * (hp * z)))
    (e_qa : qa = (((6 : ℝ) * ((Sh * w) - u7)) + (t2 * (((6 : ℝ) * (S * ((S * w) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))))
    (e_qb : qb = (((4 : ℝ) * mq) - ((12 : ℝ) * (S * hw))))
    (e_q : q = (Q0 + (t * ((h * qa) + (t * qb)))))
    : 16 * EHForm.q0 h * nFb m k aa bb = (1 - h) ^ 2 * (t * q) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst ea eb
  unfold EHForm.q0 nFb
  subst e_h2 e_w e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_Q0 e_qa e_qb e_q
  linear_combination (-16 + 2 * ((1 + (1 - h) * S * t ^ 2) ^ 3 - 3 * (1 + (1 - h) * S * t ^ 2) * (h + (1 - h) * t) ^ 2)) * Hm + (16 * (h + (1 - h) * t)) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_r3 {h t S m k aa bb h2 w r q0 hp hm t2 S2 S3 hw mw mq P0 va vb V11 : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t)
    (e_h2 : h2 = (h * h))
    (e_w : w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)))
    (e_r : r = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)))
    (e_q0 : q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_S2 : S2 = (S * S))
    (e_S3 : S3 = (S2 * S))
    (e_hw : hw = (h2 * w))
    (e_mw : mw = (hm * w))
    (e_mq : mq = (hm * q0))
    (e_P0 : P0 = (hp * (hp * r)))
    (e_va : va = ((t2 * ((w * ((S * (((3 : ℝ) * h2) - (21 : ℝ))) - hm)) + (t2 * (((S * mw) * (((27 : ℝ) * S) + hm)) - ((9 : ℝ) * (t2 * (S3 * (hm * mw)))))))) - ((3 : ℝ) * (hp * w))))
    (e_vb : vb = (((S * (hp * ((h2 * ((h2 * ((18 : ℝ) - h2)) - (153 : ℝ))) + (280 : ℝ)))) + ((3 : ℝ) * hw)) + (t2 * ((t2 * ((S3 * (hm * ((h2 * ((h2 * (((9 : ℝ) * h2) - (50 : ℝ))) + (473 : ℝ))) + (224 : ℝ)))) - ((8 : ℝ) * (t2 * (S2 * (S2 * (hm * mq))))))) - (S * ((S * ((h2 * ((h2 * (((25 : ℝ) * h2) - (138 : ℝ))) + (777 : ℝ))) + (56 : ℝ))) + ((3 : ℝ) * (h2 * mw))))))))
    (e_V11 : V11 = (P0 + (t * ((h * va) + (t * vb)))))
    : 16 * EHForm.q0 h * (nFaa m k aa bb * (aa ^ 2 - 1) + nFa m k aa bb * aa) = -(2 * (1 - h) ^ 2 * (V11)) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst ea eb
  unfold EHForm.q0 nFaa nFa
  subst e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_hw e_mw e_mq e_P0 e_va e_vb e_V11
  linear_combination ((12 * (1 + (1 - h) * S * t ^ 2) * (h + (1 - h) * t)) * ((1 + (1 - h) * S * t ^ 2) ^ 2 - 1) + (2 * (3 * (1 + (1 - h) * S * t ^ 2) ^ 2 * (h + (1 - h) * t) - (h + (1 - h) * t) ^ 3)) * (1 + (1 - h) * S * t ^ 2)) * Hm + ((-16) * ((1 + (1 - h) * S * t ^ 2) ^ 2 - 1) + (-16 * (1 + (1 - h) * S * t ^ 2)) * (1 + (1 - h) * S * t ^ 2)) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_r4 {h t S m k aa bb h2 w q0 hp hm t2 S2 S3 z Sh hw mw mq W0 wa wb V22 : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t)
    (e_h2 : h2 = (h * h))
    (e_w : w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)))
    (e_q0 : q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_S2 : S2 = (S * S))
    (e_S3 : S3 = (S2 * S))
    (e_z : z = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)))
    (e_Sh : Sh = (S * hp))
    (e_hw : hw = (h2 * w))
    (e_mw : mw = (hm * w))
    (e_mq : mq = (hm * q0))
    (e_W0 : W0 = ((-1 : ℝ) * (hp * (hp * z))))
    (e_wa : wa = (((3 : ℝ) * (hp * ((h2 * ((62 : ℝ) - ((3 : ℝ) * h2))) + (181 : ℝ)))) + (t2 * (((t2 * ((t2 * (S3 * (hm * mw))) - ((3 : ℝ) * ((S * mw) * (S + ((3 : ℝ) * hm)))))) - (S * ((h2 * ((h2 * (((27 : ℝ) * h2) - (63 : ℝ))) + (477 : ℝ))) - (153 : ℝ)))) - (hm * ((h2 * (((23 : ℝ) * h2) - (302 : ℝ))) - (377 : ℝ)))))))
    (e_wb : wb = (((((9 : ℝ) * (Sh * hw)) + (h2 * ((h2 * (((23 : ℝ) * h2) - (390 : ℝ))) - (633 : ℝ)))) + (280 : ℝ)) + (t2 * (((((3 : ℝ) * (S2 * hw)) + ((27 : ℝ) * (S * (h2 * mw)))) - ((8 : ℝ) * (hm * mq))) - (t2 * (S3 * (h2 * mw)))))))
    (e_V22 : V22 = (W0 + (t * ((h * wa) + (t * wb)))))
    : 16 * EHForm.q0 h * (nFbb m k aa bb * (1 - bb ^ 2) - nFb m k aa bb * bb) = -(2 * (1 - h) ^ 2 * (V22)) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst ea eb
  unfold EHForm.q0 nFbb nFb
  subst e_h2 e_w e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_Sh e_hw e_mw e_mq e_W0 e_wa e_wb e_V22
  linear_combination ((-12 * (1 + (1 - h) * S * t ^ 2) * (h + (1 - h) * t)) * (1 - (h + (1 - h) * t) ^ 2) - (-16 + 2 * ((1 + (1 - h) * S * t ^ 2) ^ 3 - 3 * (1 + (1 - h) * S * t ^ 2) * (h + (1 - h) * t) ^ 2)) * (h + (1 - h) * t)) * Hm + ((16) * (1 - (h + (1 - h) * t) ^ 2) - (16 * (h + (1 - h) * t)) * (h + (1 - h) * t)) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_r5 {h t S m k aa bb h2 w hp hm t2 S2 X : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t)
    (e_h2 : h2 = (h * h))
    (e_w : w = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_S2 : S2 = (S * S))
    (e_X : X = (((3 : ℝ) * w) * ((hp - ((2 : ℝ) * (t * h))) + (t2 * ((((2 : ℝ) * S) + hm) - (t2 * (S2 * hm)))))))
    : 16 * EHForm.q0 h * nFab m aa bb = 2 * (1 - h) * (h * X) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst ea eb
  unfold EHForm.q0 nFab
  subst e_h2 e_w e_hp e_hm e_t2 e_S2 e_X
  linear_combination (6 * ((1 + (1 - h) * S * t ^ 2) ^ 2 - (h + (1 - h) * t) ^ 2)) * Hm + 0 * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_D {h t S r z nua nub va vb wa wb pa pb qa qb X e1 e2 hp hm t2 Sh nu0 P0 W0 p0 Q0 nu V11 V22 p q g2 g q2 Sp m11 m22 c1 c2 c3 c4 c5 c6 tail b Y F1 F2 F : ℝ}
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_Sh : Sh = (S * hp))
    (e_nu0 : nu0 = (hp * (z - ((2 : ℝ) * (Sh * r)))))
    (e_P0 : P0 = (hp * (hp * r)))
    (e_W0 : W0 = ((-1 : ℝ) * (hp * (hp * z))))
    (e_p0 : p0 = ((2 : ℝ) * P0))
    (e_Q0 : Q0 = ((2 : ℝ) * (hp * z)))
    (e_nu : nu = (nu0 + (t * ((h * nua) + (t * nub)))))
    (e_V11 : V11 = (P0 + (t * ((h * va) + (t * vb)))))
    (e_V22 : V22 = (W0 + (t * ((h * wa) + (t * wb)))))
    (e_p : p = (p0 + (t * ((h * pa) + (t * pb)))))
    (e_q : q = (Q0 + (t * ((h * qa) + (t * qb)))))
    (e_g2 : g2 = (hp + (t * ((t * hm) - ((2 : ℝ) * h)))))
    (e_g : g = ((2 : ℝ) - (t2 * (S * hm))))
    (e_q2 : q2 = (q * q))
    (e_Sp : Sp = (S * (p * p)))
    (e_m11 : m11 = (((4 : ℝ) * (nu * V11)) + (g * Sp)))
    (e_m22 : m22 = (((4 : ℝ) * (nu * V22)) + (g2 * q2)))
    (e_c1 : c1 = ((4 : ℝ) * (V11 * V22)))
    (e_c2 : c2 = (((4 : ℝ) * (nu0 * V22)) + (g2 * q2)))
    (e_c3 : c3 = (((4 : ℝ) * (nu0 * P0)) + (g * Sp)))
    (e_c4 : c4 = (P0 * q2))
    (e_c5 : c5 = (P0 * (hp * (q + Q0))))
    (e_c6 : c6 = (((2 : ℝ) * S) * (W0 * (p + p0))))
    (e_tail : tail = ((X * (S * (g * g2))) * (((2 : ℝ) * (p * q)) + ((4 : ℝ) * (t * (nu * (h * X)))))))
    (e_b : b = (h - (t * hm)))
    (e_Y : Y = (e2 * m11))
    (e_F1 : F1 = ((((((((c1 * nua) + (c2 * va)) + (c3 * wa)) - ((2 : ℝ) * c4)) + (c5 * qa)) + (c6 * pa)) - tail) - Y))
    (e_F2 : F2 = (((((((((c1 * nub) + (c2 * vb)) + (c3 * wb)) + (hm * c4)) + (c5 * qb)) - ((W0 * Sp) * (S * hm))) + (c6 * pb)) + (hm * Y)) - (e1 * (m22 - (((4 : ℝ) * (t * nu)) * (b * e2))))))
    (e_F : F = ((h * F1) + (t * F2)))
    : 4 * (t ^ 2 * nu) * ((V11 - t ^ 2 * e1) * (V22 - t * b * e2) - (h * X) ^ 2 * ((t ^ 2 * (S * g)) * g2)) + (V11 - t ^ 2 * e1) * g2 * (t * q) ^ 2 + (V22 - t * b * e2) * (t ^ 2 * (S * g)) * p ^ 2 - 2 * (h * X) * p * (t * q) * ((t ^ 2 * (S * g)) * g2) = t ^ 3 * F := by
  subst e_hp e_hm e_t2 e_Sh e_nu0 e_P0 e_W0 e_p0 e_Q0 e_nu e_V11 e_V22 e_p e_q e_g2 e_g e_q2 e_Sp e_m11 e_m22 e_c1 e_c2 e_c3 e_c4 e_c5 e_c6 e_tail e_b e_Y e_F1 e_F2 e_F
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch1_J {t S nu p q g g2 a b e t2 q2 Sp s1 G tG s2 tq ab J : ℝ}
    (e_t2 : t2 = (t * t))
    (e_q2 : q2 = (q * q))
    (e_Sp : Sp = (S * (p * p)))
    (e_s1 : s1 = ((1 : ℝ) - ((2 : ℝ) * (e * g2))))
    (e_G : G = (S * g))
    (e_tG : tG = (t2 * G))
    (e_s2 : s2 = ((1 : ℝ) + ((2 : ℝ) * (e * tG))))
    (e_tq : tq = (t * q))
    (e_ab : ab = (a * b))
    (e_J : J = ((((((4 : ℝ) * ((t2 * (nu * nu)) * (s1 * s2))) + ((4 : ℝ) * (nu * (((s1 * (a * tG)) * p) + ((s2 * (b * g2)) * tq))))) + ((Sp * g) * ((tG * s1) - (e * (g2 * g2))))) + ((g2 * q2) * ((g2 * s2) + (e * (tG * tG))))) + ((2 : ℝ) * ((ab * (G * g2)) * (p * tq)))))
    : 4 * (t ^ 2 * nu) ^ 2 * ((1 - 2 * (e * g2)) * (1 + 2 * (e * (t ^ 2 * (S * g))))) + 4 * (t ^ 2 * nu) * ((1 - 2 * (e * g2)) * a * (t ^ 2 * (S * g)) * p + (1 + 2 * (e * (t ^ 2 * (S * g)))) * b * g2 * (t * q)) + (t ^ 2 * (S * g)) * p ^ 2 * ((t ^ 2 * (S * g)) * (1 - 2 * (e * g2)) - e * g2 ^ 2) + g2 * (t * q) ^ 2 * (g2 * (1 + 2 * (e * (t ^ 2 * (S * g)))) + e * (t ^ 2 * (S * g)) ^ 2) + 2 * a * b * ((t ^ 2 * (S * g)) * g2) * p * (t * q) = t ^ 2 * J := by
  subst e_t2 e_q2 e_Sp e_s1 e_G e_tG e_s2 e_tq e_ab e_J
  ring

end

end BirkhoffGlobalSection.EHCheck

namespace BirkhoffGlobalSection.EHCheck

open EHDer EHForm EHRed EHAlg

noncomputable section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_r0 {h u W E m k aa bb u2 B e Q0 Q1 R0 R1 nu0 nu1 nu : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_Q0 : Q0 = (384 : ℝ))
    (e_Q1 : Q1 = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-2 : ℝ)) + (2 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-1 : ℝ)) + ((u * (10 : ℝ)) + (-8 : ℝ)))) + ((u * (6 : ℝ)) + (-7 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (-16 : ℝ)) + (10 : ℝ)))) + ((u * (-30 : ℝ)) + (30 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (8 : ℝ)) + (-8 : ℝ)))) + ((u * (48 : ℝ)) + (-60 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-16 : ℝ)) + ((u * (-32 : ℝ)) + (8 : ℝ)))) + ((u * (-24 : ℝ)) + (104 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (32 : ℝ)) + (64 : ℝ)))) + ((u * (96 : ℝ)) + (-240 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))))
    (e_R0 : R0 = (64 : ℝ))
    (e_R1 : R1 = (((u * ((u * ((u * (-16 : ℝ)) + (-32 : ℝ))) + (336 : ℝ))) + (-256 : ℝ)) + (u * (E * ((e * ((e * ((e * ((u * ((u * ((u * (u + (-6 : ℝ))) + (13 : ℝ))) + (-12 : ℝ))) + (4 : ℝ))) + ((u * ((u * ((u * ((u * (-4 : ℝ)) + (22 : ℝ))) + (-42 : ℝ))) + (32 : ℝ))) + (-8 : ℝ)))) + (u * (u * ((u * ((u * (-4 : ℝ)) + (16 : ℝ))) + (-12 : ℝ)))))) + ((u * ((u * ((u * ((u * (16 : ℝ)) + (-40 : ℝ))) + (-56 : ℝ))) + (96 : ℝ))) + (-32 : ℝ)))))))
    (e_nu0 : nu0 = ((288 : ℝ) - ((W * Q0) + (E * R0))))
    (e_nu1 : nu1 = ((-96 : ℝ) - ((W * Q1) + (E * R1))))
    (e_nu : nu = (nu0 + (u * nu1)))
    : 16 * EHForm.q0 h * nF m k aa bb = (1 - h) ^ 3 * (u ^ 2 * nu) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst eh
  subst ea eb
  unfold EHForm.q0 nF
  subst e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_nu0 e_nu1 e_nu
  linear_combination (16 * (-(1 - E * u ^ 2 * (W * u ^ 2)) + ((1 + E * u ^ 2 * (1 - u)) ^ 3 * (1 - E * u ^ 2 * (W * u ^ 2)) - (1 + E * u ^ 2 * (1 - u)) * (1 - E * u ^ 2 * (W * u ^ 2)) ^ 3) / 8)) * Hm + (-8 * ((1 + E * u ^ 2 * (1 - u)) ^ 2 - (1 - E * u ^ 2 * (W * u ^ 2)) ^ 2)) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_r1 {h u W E m k aa bb u2 B e Qu Ru p1 p : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_Qu : Qu = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (-2 : ℝ))) + ((u * ((u * (6 : ℝ)) + (-12 : ℝ))) + (6 : ℝ)))) + ((B * ((B * (10 : ℝ)) + (6 : ℝ))) + ((u * ((u * (-30 : ℝ)) + (48 : ℝ))) + (-18 : ℝ))))) + ((B * ((B * (-16 : ℝ)) + (-30 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-36 : ℝ))) + (-12 : ℝ))))) + ((B * ((B * (8 : ℝ)) + (48 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (-48 : ℝ))) + (72 : ℝ))))) + ((B * ((B * (-32 : ℝ)) + (-24 : ℝ))) + ((u * ((u * (96 : ℝ)) + (-144 : ℝ))) + (48 : ℝ))))) + ((B * ((B * (32 : ℝ)) + (96 : ℝ))) + ((u * (u * (-96 : ℝ))) + (96 : ℝ))))) + ((B * (-96 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))))
    (e_Ru : Ru = ((e * ((e * ((e * ((e * ((u * ((u * ((u * (4 : ℝ)) + (-18 : ℝ))) + (26 : ℝ))) + (-12 : ℝ))) + ((u * ((u * ((u * (-16 : ℝ)) + (66 : ℝ))) + (-84 : ℝ))) + (32 : ℝ)))) + (u * ((u * ((u * (-16 : ℝ)) + (48 : ℝ))) + (-24 : ℝ))))) + ((u * ((u * ((u * (64 : ℝ)) + (-120 : ℝ))) + (-112 : ℝ))) + (96 : ℝ)))) + ((u * ((u * ((u * (-64 : ℝ)) + (-96 : ℝ))) + (672 : ℝ))) + (-256 : ℝ))))
    (e_p1 : p1 = ((-288 : ℝ) - ((W * Qu) + (E * Ru))))
    (e_p : p = ((576 : ℝ) + (u * p1)))
    : 16 * EHForm.q0 h * nFa m k aa bb = -((1 - h) ^ 2 * (u * p)) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst eh
  subst ea eb
  unfold EHForm.q0 nFa
  subst e_u2 e_B e_e e_Qu e_Ru e_p1 e_p
  linear_combination (2 * (3 * (1 + E * u ^ 2 * (1 - u)) ^ 2 * (1 - E * u ^ 2 * (W * u ^ 2)) - (1 - E * u ^ 2 * (W * u ^ 2)) ^ 3)) * Hm + (-16 * (1 + E * u ^ 2 * (1 - u))) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_r2 {h u W E m k aa bb u2 B e qq1 qq : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_qq1 : qq1 = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-288 : ℝ)) + ((u * (-192 : ℝ)) + (192 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-6 : ℝ)) + (6 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-4 : ℝ)) + ((u * (30 : ℝ)) + (-24 : ℝ)))) + ((u * (12 : ℝ)) + (-14 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (-48 : ℝ)) + (30 : ℝ)))) + ((u * (-60 : ℝ)) + (60 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (24 : ℝ)) + (-24 : ℝ)))) + ((u * (96 : ℝ)) + (-120 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-64 : ℝ)) + ((u * (-96 : ℝ)) + (24 : ℝ)))) + ((u * (-48 : ℝ)) + (208 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (64 : ℝ)) + ((u * (96 : ℝ)) + (192 : ℝ)))) + ((u * (192 : ℝ)) + (-480 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))))
    (e_qq : qq = ((384 : ℝ) + (u * qq1)))
    : 16 * EHForm.q0 h * nFb m k aa bb = (1 - h) ^ 2 * (qq) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst eh
  subst ea eb
  unfold EHForm.q0 nFb
  subst e_u2 e_B e_e e_qq1 e_qq
  linear_combination (-16 + 2 * ((1 + E * u ^ 2 * (1 - u)) ^ 3 - 3 * (1 + E * u ^ 2 * (1 - u)) * (1 - E * u ^ 2 * (W * u ^ 2)) ^ 2)) * Hm + (16 * (1 - E * u ^ 2 * (W * u ^ 2))) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_r3 {h u W E m k aa bb u2 B e Qu Ru nA21 nA2 gm1 a p1 p v1 v : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_Qu : Qu = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (-2 : ℝ))) + ((u * ((u * (6 : ℝ)) + (-12 : ℝ))) + (6 : ℝ)))) + ((B * ((B * (10 : ℝ)) + (6 : ℝ))) + ((u * ((u * (-30 : ℝ)) + (48 : ℝ))) + (-18 : ℝ))))) + ((B * ((B * (-16 : ℝ)) + (-30 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-36 : ℝ))) + (-12 : ℝ))))) + ((B * ((B * (8 : ℝ)) + (48 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (-48 : ℝ))) + (72 : ℝ))))) + ((B * ((B * (-32 : ℝ)) + (-24 : ℝ))) + ((u * ((u * (96 : ℝ)) + (-144 : ℝ))) + (48 : ℝ))))) + ((B * ((B * (32 : ℝ)) + (96 : ℝ))) + ((u * (u * (-96 : ℝ))) + (96 : ℝ))))) + ((B * (-96 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))))
    (e_Ru : Ru = ((e * ((e * ((e * ((e * ((u * ((u * ((u * (4 : ℝ)) + (-18 : ℝ))) + (26 : ℝ))) + (-12 : ℝ))) + ((u * ((u * ((u * (-16 : ℝ)) + (66 : ℝ))) + (-84 : ℝ))) + (32 : ℝ)))) + (u * ((u * ((u * (-16 : ℝ)) + (48 : ℝ))) + (-24 : ℝ))))) + ((u * ((u * ((u * (64 : ℝ)) + (-120 : ℝ))) + (-112 : ℝ))) + (96 : ℝ)))) + ((u * ((u * ((u * (-64 : ℝ)) + (-96 : ℝ))) + (672 : ℝ))) + (-256 : ℝ))))
    (e_nA21 : nA21 = ((-576 : ℝ) + (u * ((W * (-192 : ℝ)) + (E * ((e * ((e * ((e * ((e * ((e * (B * ((u * (-12 : ℝ)) + (12 : ℝ)))) + ((B * ((u * (60 : ℝ)) + (-48 : ℝ))) + ((u * ((u * (-12 : ℝ)) + (36 : ℝ))) + (-26 : ℝ))))) + ((B * ((u * (-96 : ℝ)) + (36 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-132 : ℝ))) + (84 : ℝ))))) + ((B * ((u * (48 : ℝ)) + (48 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-96 : ℝ))) + (24 : ℝ))))) + ((B * ((u * (-192 : ℝ)) + (144 : ℝ))) + ((u * ((u * (-192 : ℝ)) + (240 : ℝ))) + (112 : ℝ))))) + ((B * (u * (192 : ℝ))) + ((u * ((u * (192 : ℝ)) + (192 : ℝ))) + (-672 : ℝ)))))))))
    (e_nA2 : nA2 = ((576 : ℝ) + (u * nA21)))
    (e_gm1 : gm1 = ((-2 : ℝ) + (u * (E * ((u * (u + (-2 : ℝ))) + (1 : ℝ))))))
    (e_a : a = ((e * ((u * (-1 : ℝ)) + (1 : ℝ))) + (1 : ℝ)))
    (e_p1 : p1 = ((-288 : ℝ) - ((W * Qu) + (E * Ru))))
    (e_p : p = ((576 : ℝ) + (u * p1)))
    (e_v1 : v1 = (((a * p) - (gm1 * nA2)) - ((2 : ℝ) * nA21)))
    (e_v : v = ((-1152 : ℝ) + (u * v1)))
    : 16 * EHForm.q0 h * (nFaa m k aa bb * (aa ^ 2 - 1) + nFa m k aa bb * aa) = -(2 * (1 - h) ^ 2 * (v / 2)) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst eh
  subst ea eb
  unfold EHForm.q0 nFaa nFa
  subst e_u2 e_B e_e e_Qu e_Ru e_nA21 e_nA2 e_gm1 e_a e_p1 e_p e_v1 e_v
  linear_combination ((12 * (1 + E * u ^ 2 * (1 - u)) * (1 - E * u ^ 2 * (W * u ^ 2))) * ((1 + E * u ^ 2 * (1 - u)) ^ 2 - 1) + (2 * (3 * (1 + E * u ^ 2 * (1 - u)) ^ 2 * (1 - E * u ^ 2 * (W * u ^ 2)) - (1 - E * u ^ 2 * (W * u ^ 2)) ^ 3)) * (1 + E * u ^ 2 * (1 - u))) * Hm + ((-16) * ((1 + E * u ^ 2 * (1 - u)) ^ 2 - 1) + (-16 * (1 + E * u ^ 2 * (1 - u))) * (1 + E * u ^ 2 * (1 - u))) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_r4 {h u W E m k aa bb u2 B e qq1 qq nBB g2 w1 w : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_qq1 : qq1 = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-288 : ℝ)) + ((u * (-192 : ℝ)) + (192 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-6 : ℝ)) + (6 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-4 : ℝ)) + ((u * (30 : ℝ)) + (-24 : ℝ)))) + ((u * (12 : ℝ)) + (-14 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (-48 : ℝ)) + (30 : ℝ)))) + ((u * (-60 : ℝ)) + (60 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (24 : ℝ)) + (-24 : ℝ)))) + ((u * (96 : ℝ)) + (-120 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-64 : ℝ)) + ((u * (-96 : ℝ)) + (24 : ℝ)))) + ((u * (-48 : ℝ)) + (208 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (64 : ℝ)) + ((u * (96 : ℝ)) + (192 : ℝ)))) + ((u * (192 : ℝ)) + (-480 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))))
    (e_qq : qq = ((384 : ℝ) + (u * qq1)))
    (e_nBB : nBB = ((e * ((e * ((e * ((e * ((e * ((e * (B * ((u * (12 : ℝ)) + (-12 : ℝ)))) + ((B * ((B * (12 : ℝ)) + ((u * (-60 : ℝ)) + (48 : ℝ)))) + ((u * (-12 : ℝ)) + (14 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + ((u * (96 : ℝ)) + (-60 : ℝ)))) + ((u * (60 : ℝ)) + (-60 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + ((u * (-48 : ℝ)) + (48 : ℝ)))) + ((u * (-96 : ℝ)) + (120 : ℝ))))) + ((B * ((B * (192 : ℝ)) + ((u * (192 : ℝ)) + (-48 : ℝ)))) + ((u * (48 : ℝ)) + (-208 : ℝ))))) + ((B * ((B * (-192 : ℝ)) + ((u * (-192 : ℝ)) + (-384 : ℝ)))) + ((u * (-192 : ℝ)) + (480 : ℝ))))) + ((B * (576 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))))
    (e_g2 : g2 = ((2 : ℝ) - (e * B)))
    (e_w1 : w1 = (qq1 - (u * ((W * (g2 * nBB)) + (e * (W * qq))))))
    (e_w : w = ((384 : ℝ) + (u * w1)))
    : 16 * EHForm.q0 h * (nFbb m k aa bb * (1 - bb ^ 2) - nFb m k aa bb * bb) = -(2 * (1 - h) ^ 2 * (w / 2)) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst eh
  subst ea eb
  unfold EHForm.q0 nFbb nFb
  subst e_u2 e_B e_e e_qq1 e_qq e_nBB e_g2 e_w1 e_w
  linear_combination ((-12 * (1 + E * u ^ 2 * (1 - u)) * (1 - E * u ^ 2 * (W * u ^ 2))) * (1 - (1 - E * u ^ 2 * (W * u ^ 2)) ^ 2) - (-16 + 2 * ((1 + E * u ^ 2 * (1 - u)) ^ 3 - 3 * (1 + E * u ^ 2 * (1 - u)) * (1 - E * u ^ 2 * (W * u ^ 2)) ^ 2)) * (1 - E * u ^ 2 * (W * u ^ 2))) * Hm + ((16) * (1 - (1 - E * u ^ 2 * (W * u ^ 2)) ^ 2) - (16 * (1 - E * u ^ 2 * (W * u ^ 2))) * (1 - E * u ^ 2 * (W * u ^ 2))) * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_r5 {h u W E m k aa bb u2 B e x : ℝ}
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_x : x = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (3 : ℝ))) + ((u * ((u * (-3 : ℝ)) + (6 : ℝ))) + (-3 : ℝ)))) + ((B * ((B * (-15 : ℝ)) + (-6 : ℝ))) + ((u * ((u * (15 : ℝ)) + (-24 : ℝ))) + (9 : ℝ))))) + ((B * ((B * (24 : ℝ)) + (30 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (18 : ℝ))) + (6 : ℝ))))) + ((B * ((B * (-12 : ℝ)) + (-48 : ℝ))) + ((u * ((u * (12 : ℝ)) + (24 : ℝ))) + (-36 : ℝ))))) + ((B * ((B * (48 : ℝ)) + (24 : ℝ))) + ((u * ((u * (-48 : ℝ)) + (72 : ℝ))) + (-24 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + (-96 : ℝ))) + ((u * (u * (48 : ℝ))) + (-48 : ℝ))))) + ((B * (96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))))
    : 16 * EHForm.q0 h * nFab m aa bb = 2 * (1 - h) * (x) := by
  unfold EHForm.q0 EHForm.ww at Hm
  unfold EHForm.q0 EHForm.kq at Hk
  subst eh
  subst ea eb
  unfold EHForm.q0 nFab
  subst e_u2 e_B e_e e_x
  linear_combination (6 * ((1 + E * u ^ 2 * (1 - u)) ^ 2 - (1 - E * u ^ 2 * (W * u ^ 2)) ^ 2)) * Hm + 0 * Hk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_D {u W E qq1 p1 nu1 v1 w1 gm1 x e1 e2 e u2 B Q0 R0 qq gm g2 nu0 nu p v w Wg q2 p2 pq gW vw T m11 m22 F : ℝ}
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_Q0 : Q0 = (384 : ℝ))
    (e_R0 : R0 = (64 : ℝ))
    (e_qq : qq = ((384 : ℝ) + (u * qq1)))
    (e_gm : gm = ((2 : ℝ) + (u * gm1)))
    (e_g2 : g2 = ((2 : ℝ) - (e * B)))
    (e_nu0 : nu0 = ((288 : ℝ) - ((W * Q0) + (E * R0))))
    (e_nu : nu = (nu0 + (u * nu1)))
    (e_p : p = ((576 : ℝ) + (u * p1)))
    (e_v : v = ((-1152 : ℝ) + (u * v1)))
    (e_w : w = ((384 : ℝ) + (u * w1)))
    (e_Wg : Wg = (W * g2))
    (e_q2 : q2 = (qq * qq))
    (e_p2 : p2 = (p * p))
    (e_pq : pq = (p * qq))
    (e_gW : gW = (gm * Wg))
    (e_vw : vw = (v * w))
    (e_T : T = (((((((((2 : ℝ) * (vw * nu1)) + ((2 : ℝ) * ((nu0 * w) * v1))) - ((2304 : ℝ) * (nu0 * w1))) + ((Wg * q2) * v1)) - ((2304 : ℝ) * (W * ((qq + (384 : ℝ)) * qq1)))) + ((1152 : ℝ) * (((W * e) * (W * u)) * q2))) + ((gm * p2) * w1)) + ((384 : ℝ) * ((p2 * gm1) + ((2 : ℝ) * ((p + (576 : ℝ)) * p1))))))
    (e_m11 : m11 = (((2 : ℝ) * (nu * v)) + (gm * p2)))
    (e_m22 : m22 = (((2 : ℝ) * (nu * w)) + (Wg * q2)))
    (e_F : F = ((((T - (gW * (((4 : ℝ) * (x * pq)) + ((8 : ℝ) * (u * (nu * (x * x))))))) - ((2 : ℝ) * (e1 * m22))) - ((2 : ℝ) * (u * (e2 * m11)))) + ((8 : ℝ) * (u2 * (nu * (e1 * e2))))))
    : 2 * (4 * (u ^ 2 * nu) * ((v / 2 - u * e1) * (w / 2 - u ^ 2 * e2) - x ^ 2 * (gm * (u ^ 2 * Wg))) + (v / 2 - u * e1) * (u ^ 2 * Wg) * qq ^ 2 + (w / 2 - u ^ 2 * e2) * gm * (u * p) ^ 2 - 2 * x * (u * p) * qq * (gm * (u ^ 2 * Wg))) = u ^ 2 * (u * F + 56623104 * E) := by
  subst e_u2 e_B e_Q0 e_R0 e_qq e_gm e_g2 e_nu0 e_nu e_p e_v e_w e_Wg e_q2 e_p2 e_pq e_gW e_vw e_T e_m11 e_m22 e_F
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem ch2_J {u nu p qq gm Wg a b e u2 q2 p2 pq gW uW s1 s2 gp Wq J : ℝ}
    (e_u2 : u2 = (u * u))
    (e_q2 : q2 = (qq * qq))
    (e_p2 : p2 = (p * p))
    (e_pq : pq = (p * qq))
    (e_gW : gW = (gm * Wg))
    (e_uW : uW = (u2 * Wg))
    (e_s1 : s1 = ((1 : ℝ) - ((2 : ℝ) * (e * uW))))
    (e_s2 : s2 = ((1 : ℝ) + ((2 : ℝ) * (e * gm))))
    (e_gp : gp = (gm * p2))
    (e_Wq : Wq = (Wg * q2))
    (e_J : J = ((((((4 : ℝ) * ((u2 * (nu * nu)) * (s1 * s2))) + ((4 : ℝ) * (nu * (((s1 * (a * gm)) * (u * p)) + ((s2 * (b * uW)) * qq))))) + (gp * ((gm * s1) - (e * (uW * uW))))) + (Wq * ((uW * s2) + (e * (gm * gm))))) + ((2 : ℝ) * (((a * b) * gW) * (u * pq)))))
    : 4 * (u ^ 2 * nu) ^ 2 * ((1 - 2 * (e * (u ^ 2 * Wg))) * (1 + 2 * (e * gm))) + 4 * (u ^ 2 * nu) * ((1 - 2 * (e * (u ^ 2 * Wg))) * a * gm * (u * p) + (1 + 2 * (e * gm)) * b * (u ^ 2 * Wg) * qq) + gm * (u * p) ^ 2 * (gm * (1 - 2 * (e * (u ^ 2 * Wg))) - e * (u ^ 2 * Wg) ^ 2) + (u ^ 2 * Wg) * qq ^ 2 * ((u ^ 2 * Wg) * (1 + 2 * (e * gm)) + e * gm ^ 2) + 2 * a * b * (gm * (u ^ 2 * Wg)) * (u * p) * qq = u ^ 2 * J := by
  subst e_u2 e_q2 e_p2 e_pq e_gW e_uW e_s1 e_s2 e_gp e_Wq e_J
  ring

end

end BirkhoffGlobalSection.EHCheck

namespace BirkhoffGlobalSection.EHCheck

open EHDer EHForm EHRed EHAlg

noncomputable section

private theorem amgm {q G n l k : ℝ} (hq : 0 ≤ q) (hG : 0 ≤ G) (hn : 0 ≤ n) (hl : 0 ≤ l) (hk : 0 ≤ k) (h : 1 ≤ l * k) :
    4 * (q * G * n) ≤ (l * (q * G) + k * n) ^ 2 := by
  have h1 : 0 ≤ (l * k - 1) * (q * G * n) := mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_nonneg (l * (q * G) - k * n)]

set_option maxHeartbeats 1000000 in
private theorem ch1_core {h2 q0 hp hm t2 nu V11 p g2 g Sp m11 a b e2 e1 M e J F q V22 X h t S l1 k1 l2 k2 m k aa bb : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (t0 : 0 < t) (t1 : t ≤ 1) (S0 : 0 ≤ S)
    (hl1 : 0 < l1) (hk1 : 0 < k1) (hlk1 : 1 ≤ l1 * k1) (hl2 : 0 < l2) (hk2 : 0 < k2) (hlk2 : 1 ≤ l2 * k2)
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t) (hN : 0 < nF m k aa bb)
    (r0 : 16 * EHForm.q0 h * nF m k aa bb = (1 - h) ^ 3 * (t ^ 2 * nu))
    (r1 : 16 * EHForm.q0 h * nFa m k aa bb = -((1 - h) ^ 2 * (p)))
    (r2 : 16 * EHForm.q0 h * nFb m k aa bb = (1 - h) ^ 2 * (t * q))
    (r3 : 16 * EHForm.q0 h * (nFaa m k aa bb * (aa ^ 2 - 1) + nFa m k aa bb * aa) = -(2 * (1 - h) ^ 2 * (V11)))
    (r4 : 16 * EHForm.q0 h * (nFbb m k aa bb * (1 - bb ^ 2) - nFb m k aa bb * bb) = -(2 * (1 - h) ^ 2 * (V22)))
    (r5 : 16 * EHForm.q0 h * nFab m aa bb = 2 * (1 - h) * (h * X))
    (rD : 4 * (t ^ 2 * nu) * ((V11 - t ^ 2 * e1) * (V22 - t * b * e2) - (h * X) ^ 2 * ((t ^ 2 * (S * g)) * g2)) + (V11 - t ^ 2 * e1) * g2 * (t * q) ^ 2 + (V22 - t * b * e2) * (t ^ 2 * (S * g)) * p ^ 2 - 2 * (h * X) * p * (t * q) * ((t ^ 2 * (S * g)) * g2) = t ^ 3 * F)
    (rJ : 4 * (t ^ 2 * nu) ^ 2 * ((1 - 2 * (e * g2)) * (1 + 2 * (e * (t ^ 2 * (S * g))))) + 4 * (t ^ 2 * nu) * ((1 - 2 * (e * g2)) * a * (t ^ 2 * (S * g)) * p + (1 + 2 * (e * (t ^ 2 * (S * g)))) * b * g2 * (t * q)) + (t ^ 2 * (S * g)) * p ^ 2 * ((t ^ 2 * (S * g)) * (1 - 2 * (e * g2)) - e * g2 ^ 2) + g2 * (t * q) ^ 2 * (g2 * (1 + 2 * (e * (t ^ 2 * (S * g)))) + e * (t ^ 2 * (S * g)) ^ 2) + 2 * a * b * ((t ^ 2 * (S * g)) * g2) * p * (t * q) = t ^ 2 * J)
    (e_h2 : h2 = (h * h))
    (e_q0 : q0 = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))))
    (e_hp : hp = (h + (1 : ℝ)))
    (e_hm : hm = (h - (1 : ℝ)))
    (e_t2 : t2 = (t * t))
    (e_g2 : g2 = (hp + (t * ((t * hm) - ((2 : ℝ) * h)))))
    (e_g : g = ((2 : ℝ) - (t2 * (S * hm))))
    (e_Sp : Sp = (S * (p * p)))
    (e_m11 : m11 = (((4 : ℝ) * (nu * V11)) + (g * Sp)))
    (e_a : a = ((1 : ℝ) - (hm * (S * t2))))
    (e_b : b = (h - (t * hm)))
    (e_e2 : e2 = ((2 : ℝ) * ((l2 * (q0 * g2)) + (k2 * nu))))
    (e_e1 : e1 = ((2 : ℝ) * (a * ((l1 * (q0 * (S * g))) + (k1 * nu)))))
    (e_M : M = (m11 - ((4 : ℝ) * (nu * (t2 * e1)))))
    (e_e : e = ((1 : ℝ) - h))
    (HM : 0 < M) (HJ : 0 < J) (HF : 0 < F) : CritForm m k aa bb := by
  have he : 0 < 1 - h := by linarith only [h1]
  have hq := q0_pos h0 h1.le
  have hq0 : q0 = EHForm.q0 h := by rw [e_q0, e_h2]; unfold EHForm.q0; ring
  have ea' : aa = a := by rw [ea, e_a, e_hm, e_t2]; ring
  have eb' : bb = b := by rw [eb, e_b, e_hm]; ring
  have hbb0 : 0 ≤ bb := by rw [eb]; positivity
  have hbb1 : bb ≤ 1 := by rw [eb]; linarith only [mul_nonneg he.le (sub_nonneg.mpr t1)]
  have haa : 1 ≤ aa := by rw [ea]; linarith only [mul_nonneg (mul_nonneg he.le S0) (sq_nonneg t)]
  have hn : 0 < t ^ 2 * nu := by
    have h3 : 0 < (1 - h) ^ 3 * (t ^ 2 * nu) := by rw [← r0]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h3
  have hnu : 0 < nu := (mul_pos_iff_of_pos_left (by positivity)).mp hn
  have hg : 0 ≤ g := by
    have : g = 2 + (1 - h) * S * t ^ 2 := by rw [e_g, e_hm, e_t2]; ring
    rw [this]; positivity
  have hg1 : aa ^ 2 - 1 = (1 - h) * (t ^ 2 * (S * g)) := by rw [ea, e_g, e_hm, e_t2]; ring
  have hg2 : 1 - bb ^ 2 = (1 - h) * g2 := by rw [eb, e_g2, e_hp, e_hm]; ring
  have hg20 : 0 ≤ g2 := by
    have : g2 = (1 - t) * (1 + bb) := by rw [e_g2, e_hp, e_hm, eb]; ring
    rw [this]; exact mul_nonneg (by linarith only [t1]) (by linarith only [hbb0])
  have hSg := mul_nonneg S0 hg
  have he1 : 0 ≤ e1 := by rw [e_e1, ← ea', hq0]; positivity
  have he2 : 0 ≤ e2 := by rw [e_e2, hq0]; positivity
  refine crit_of_scaled he hq haa hbb0 hbb1 hn r0 r1 r2 r3 r4 r5 hg1 hg2
    (E1 := t ^ 2 * e1) (E2 := t * b * e2) (by positivity) (by rw [← eb']; positivity) ?_ ?_ (Or.inl ?_) ?_ ?_
  · have := amgm hq.le hSg hnu.le hl1.le hk1.le hlk1
    have h4 : (t ^ 2 * e1) ^ 2 = 4 * aa ^ 2 * t ^ 4 * (l1 * (EHForm.q0 h * (S * g)) + k1 * nu) ^ 2 := by
      rw [e_e1, ← ea', hq0]; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * aa ^ 2 * t ^ 4)
    linarith only [h5]
  · have := amgm hq.le hg20 hnu.le hl2.le hk2.le hlk2
    have h4 : (t * b * e2) ^ 2 = 4 * bb ^ 2 * t ^ 2 * (l2 * (EHForm.q0 h * g2) + k2 * nu) ^ 2 := by
      rw [e_e2, ← eb', hq0]; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * bb ^ 2 * t ^ 2)
    linarith only [h5]
  · have h3 := mul_pos (pow_pos t0 2) HM
    rw [e_M, e_m11, e_Sp, e_t2] at h3
    linarith only [h3]
  · rw [rD]; exact mul_pos (pow_pos t0 3) HF
  · have h3 := mul_pos (pow_pos t0 2) HJ
    rw [← rJ, ← ea', ← eb', e_e] at h3
    exact h3

set_option maxHeartbeats 4000000 in
private theorem ch1_crit {h t S l1 k1 l2 k2 m k aa bb : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (t0 : 0 < t) (t1 : t ≤ 1) (S0 : 0 ≤ S)
    (hl1 : 0 < l1) (hk1 : 0 < k1) (hlk1 : 1 ≤ l1 * k1) (hl2 : 0 < l2) (hk2 : 0 < k2) (hlk2 : 1 ≤ l2 * k2)
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t) (hN : 0 < nF m k aa bb)
    (H : cell1R h t S l1 k1 l2 k2) : CritForm m k aa bb := by
  obtain ⟨h2, e_h2⟩ : ∃ zz : ℝ, zz = (h * h) := ⟨_, rfl⟩
  obtain ⟨w, e_w⟩ : ∃ zz : ℝ, zz = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨r, e_r⟩ : ∃ zz : ℝ, zz = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨q0, e_q0⟩ : ∃ zz : ℝ, zz = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))) := ⟨_, rfl⟩
  obtain ⟨hp, e_hp⟩ : ∃ zz : ℝ, zz = (h + (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨hm, e_hm⟩ : ∃ zz : ℝ, zz = (h - (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨t2, e_t2⟩ : ∃ zz : ℝ, zz = (t * t) := ⟨_, rfl⟩
  obtain ⟨S2, e_S2⟩ : ∃ zz : ℝ, zz = (S * S) := ⟨_, rfl⟩
  obtain ⟨S3, e_S3⟩ : ∃ zz : ℝ, zz = (S2 * S) := ⟨_, rfl⟩
  obtain ⟨z, e_z⟩ : ∃ zz : ℝ, zz = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨u7, e_u7⟩ : ∃ zz : ℝ, zz = ((h2 * ((18 : ℝ) - h2)) + (31 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Sh, e_Sh⟩ : ∃ zz : ℝ, zz = (S * hp) := ⟨_, rfl⟩
  obtain ⟨hw, e_hw⟩ : ∃ zz : ℝ, zz = (h2 * w) := ⟨_, rfl⟩
  obtain ⟨mw, e_mw⟩ : ∃ zz : ℝ, zz = (hm * w) := ⟨_, rfl⟩
  obtain ⟨mq, e_mq⟩ : ∃ zz : ℝ, zz = (hm * q0) := ⟨_, rfl⟩
  obtain ⟨y5, e_y5⟩ : ∃ zz : ℝ, zz = (hp * ((h2 * (((5 : ℝ) * h2) - (34 : ℝ))) + (77 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨y4, e_y4⟩ : ∃ zz : ℝ, zz = ((h2 * ((h2 * (h2 - (4 : ℝ))) + (37 : ℝ))) + (14 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨nu0, e_nu0⟩ : ∃ zz : ℝ, zz = (hp * (z - ((2 : ℝ) * (Sh * r)))) := ⟨_, rfl⟩
  obtain ⟨nua, e_nua⟩ : ∃ zz : ℝ, zz = (((2 : ℝ) * (((3 : ℝ) * (Sh * w)) - u7)) + (t2 * (((2 : ℝ) * (S * (((3 : ℝ) * (S * w)) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))) := ⟨_, rfl⟩
  obtain ⟨nub, e_nub⟩ : ∃ zz : ℝ, zz = (((mq - (S2 * y5)) - ((6 : ℝ) * (S * hw))) + (t2 * (((2 : ℝ) * (S3 * y4)) - (t2 * (S2 * (S2 * mq)))))) := ⟨_, rfl⟩
  obtain ⟨P0, e_P0⟩ : ∃ zz : ℝ, zz = (hp * (hp * r)) := ⟨_, rfl⟩
  obtain ⟨va, e_va⟩ : ∃ zz : ℝ, zz = ((t2 * ((w * ((S * (((3 : ℝ) * h2) - (21 : ℝ))) - hm)) + (t2 * (((S * mw) * (((27 : ℝ) * S) + hm)) - ((9 : ℝ) * (t2 * (S3 * (hm * mw)))))))) - ((3 : ℝ) * (hp * w))) := ⟨_, rfl⟩
  obtain ⟨vb, e_vb⟩ : ∃ zz : ℝ, zz = (((S * (hp * ((h2 * ((h2 * ((18 : ℝ) - h2)) - (153 : ℝ))) + (280 : ℝ)))) + ((3 : ℝ) * hw)) + (t2 * ((t2 * ((S3 * (hm * ((h2 * ((h2 * (((9 : ℝ) * h2) - (50 : ℝ))) + (473 : ℝ))) + (224 : ℝ)))) - ((8 : ℝ) * (t2 * (S2 * (S2 * (hm * mq))))))) - (S * ((S * ((h2 * ((h2 * (((25 : ℝ) * h2) - (138 : ℝ))) + (777 : ℝ))) + (56 : ℝ))) + ((3 : ℝ) * (h2 * mw))))))) := ⟨_, rfl⟩
  obtain ⟨W0, e_W0⟩ : ∃ zz : ℝ, zz = ((-1 : ℝ) * (hp * (hp * z))) := ⟨_, rfl⟩
  obtain ⟨wa, e_wa⟩ : ∃ zz : ℝ, zz = (((3 : ℝ) * (hp * ((h2 * ((62 : ℝ) - ((3 : ℝ) * h2))) + (181 : ℝ)))) + (t2 * (((t2 * ((t2 * (S3 * (hm * mw))) - ((3 : ℝ) * ((S * mw) * (S + ((3 : ℝ) * hm)))))) - (S * ((h2 * ((h2 * (((27 : ℝ) * h2) - (63 : ℝ))) + (477 : ℝ))) - (153 : ℝ)))) - (hm * ((h2 * (((23 : ℝ) * h2) - (302 : ℝ))) - (377 : ℝ)))))) := ⟨_, rfl⟩
  obtain ⟨wb, e_wb⟩ : ∃ zz : ℝ, zz = (((((9 : ℝ) * (Sh * hw)) + (h2 * ((h2 * (((23 : ℝ) * h2) - (390 : ℝ))) - (633 : ℝ)))) + (280 : ℝ)) + (t2 * (((((3 : ℝ) * (S2 * hw)) + ((27 : ℝ) * (S * (h2 * mw)))) - ((8 : ℝ) * (hm * mq))) - (t2 * (S3 * (h2 * mw)))))) := ⟨_, rfl⟩
  obtain ⟨pa, e_pa⟩ : ∃ zz : ℝ, zz = ((t2 * (((6 : ℝ) * (t2 * (S2 * mw))) - ((2 : ℝ) * (((6 : ℝ) * (S * w)) + mw)))) - ((6 : ℝ) * (hp * w))) := ⟨_, rfl⟩
  obtain ⟨pb, e_pb⟩ : ∃ zz : ℝ, zz = ((((2 : ℝ) * (S * y5)) + ((6 : ℝ) * hw)) + (t2 * (((4 : ℝ) * (t2 * (S3 * mq))) - ((6 : ℝ) * (S2 * y4))))) := ⟨_, rfl⟩
  obtain ⟨p0, e_p0⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) * P0) := ⟨_, rfl⟩
  obtain ⟨Q0, e_Q0⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) * (hp * z)) := ⟨_, rfl⟩
  obtain ⟨qa, e_qa⟩ : ∃ zz : ℝ, zz = (((6 : ℝ) * ((Sh * w) - u7)) + (t2 * (((6 : ℝ) * (S * ((S * w) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))) := ⟨_, rfl⟩
  obtain ⟨qb, e_qb⟩ : ∃ zz : ℝ, zz = (((4 : ℝ) * mq) - ((12 : ℝ) * (S * hw))) := ⟨_, rfl⟩
  obtain ⟨X, e_X⟩ : ∃ zz : ℝ, zz = (((3 : ℝ) * w) * ((hp - ((2 : ℝ) * (t * h))) + (t2 * ((((2 : ℝ) * S) + hm) - (t2 * (S2 * hm)))))) := ⟨_, rfl⟩
  obtain ⟨nu, e_nu⟩ : ∃ zz : ℝ, zz = (nu0 + (t * ((h * nua) + (t * nub)))) := ⟨_, rfl⟩
  obtain ⟨V11, e_V11⟩ : ∃ zz : ℝ, zz = (P0 + (t * ((h * va) + (t * vb)))) := ⟨_, rfl⟩
  obtain ⟨V22, e_V22⟩ : ∃ zz : ℝ, zz = (W0 + (t * ((h * wa) + (t * wb)))) := ⟨_, rfl⟩
  obtain ⟨p, e_p⟩ : ∃ zz : ℝ, zz = (p0 + (t * ((h * pa) + (t * pb)))) := ⟨_, rfl⟩
  obtain ⟨q, e_q⟩ : ∃ zz : ℝ, zz = (Q0 + (t * ((h * qa) + (t * qb)))) := ⟨_, rfl⟩
  obtain ⟨g2, e_g2⟩ : ∃ zz : ℝ, zz = (hp + (t * ((t * hm) - ((2 : ℝ) * h)))) := ⟨_, rfl⟩
  obtain ⟨g, e_g⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) - (t2 * (S * hm))) := ⟨_, rfl⟩
  obtain ⟨q2, e_q2⟩ : ∃ zz : ℝ, zz = (q * q) := ⟨_, rfl⟩
  obtain ⟨Sp, e_Sp⟩ : ∃ zz : ℝ, zz = (S * (p * p)) := ⟨_, rfl⟩
  obtain ⟨m11, e_m11⟩ : ∃ zz : ℝ, zz = (((4 : ℝ) * (nu * V11)) + (g * Sp)) := ⟨_, rfl⟩
  obtain ⟨m22, e_m22⟩ : ∃ zz : ℝ, zz = (((4 : ℝ) * (nu * V22)) + (g2 * q2)) := ⟨_, rfl⟩
  obtain ⟨c1, e_c1⟩ : ∃ zz : ℝ, zz = ((4 : ℝ) * (V11 * V22)) := ⟨_, rfl⟩
  obtain ⟨c2, e_c2⟩ : ∃ zz : ℝ, zz = (((4 : ℝ) * (nu0 * V22)) + (g2 * q2)) := ⟨_, rfl⟩
  obtain ⟨c3, e_c3⟩ : ∃ zz : ℝ, zz = (((4 : ℝ) * (nu0 * P0)) + (g * Sp)) := ⟨_, rfl⟩
  obtain ⟨c4, e_c4⟩ : ∃ zz : ℝ, zz = (P0 * q2) := ⟨_, rfl⟩
  obtain ⟨c5, e_c5⟩ : ∃ zz : ℝ, zz = (P0 * (hp * (q + Q0))) := ⟨_, rfl⟩
  obtain ⟨c6, e_c6⟩ : ∃ zz : ℝ, zz = (((2 : ℝ) * S) * (W0 * (p + p0))) := ⟨_, rfl⟩
  obtain ⟨tail, e_tail⟩ : ∃ zz : ℝ, zz = ((X * (S * (g * g2))) * (((2 : ℝ) * (p * q)) + ((4 : ℝ) * (t * (nu * (h * X)))))) := ⟨_, rfl⟩
  obtain ⟨a, e_a⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) - (hm * (S * t2))) := ⟨_, rfl⟩
  obtain ⟨b, e_b⟩ : ∃ zz : ℝ, zz = (h - (t * hm)) := ⟨_, rfl⟩
  obtain ⟨e2, e_e2⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) * ((l2 * (q0 * g2)) + (k2 * nu))) := ⟨_, rfl⟩
  obtain ⟨e1, e_e1⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) * (a * ((l1 * (q0 * (S * g))) + (k1 * nu)))) := ⟨_, rfl⟩
  obtain ⟨Y, e_Y⟩ : ∃ zz : ℝ, zz = (e2 * m11) := ⟨_, rfl⟩
  obtain ⟨F1, e_F1⟩ : ∃ zz : ℝ, zz = ((((((((c1 * nua) + (c2 * va)) + (c3 * wa)) - ((2 : ℝ) * c4)) + (c5 * qa)) + (c6 * pa)) - tail) - Y) := ⟨_, rfl⟩
  obtain ⟨F2, e_F2⟩ : ∃ zz : ℝ, zz = (((((((((c1 * nub) + (c2 * vb)) + (c3 * wb)) + (hm * c4)) + (c5 * qb)) - ((W0 * Sp) * (S * hm))) + (c6 * pb)) + (hm * Y)) - (e1 * (m22 - (((4 : ℝ) * (t * nu)) * (b * e2))))) := ⟨_, rfl⟩
  obtain ⟨M, e_M⟩ : ∃ zz : ℝ, zz = (m11 - ((4 : ℝ) * (nu * (t2 * e1)))) := ⟨_, rfl⟩
  obtain ⟨e, e_e⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) - h) := ⟨_, rfl⟩
  obtain ⟨s1, e_s1⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) - ((2 : ℝ) * (e * g2))) := ⟨_, rfl⟩
  obtain ⟨G, e_G⟩ : ∃ zz : ℝ, zz = (S * g) := ⟨_, rfl⟩
  obtain ⟨tG, e_tG⟩ : ∃ zz : ℝ, zz = (t2 * G) := ⟨_, rfl⟩
  obtain ⟨s2, e_s2⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) + ((2 : ℝ) * (e * tG))) := ⟨_, rfl⟩
  obtain ⟨tq, e_tq⟩ : ∃ zz : ℝ, zz = (t * q) := ⟨_, rfl⟩
  obtain ⟨ab, e_ab⟩ : ∃ zz : ℝ, zz = (a * b) := ⟨_, rfl⟩
  obtain ⟨J, e_J⟩ : ∃ zz : ℝ, zz = ((((((4 : ℝ) * ((t2 * (nu * nu)) * (s1 * s2))) + ((4 : ℝ) * (nu * (((s1 * (a * tG)) * p) + ((s2 * (b * g2)) * tq))))) + ((Sp * g) * ((tG * s1) - (e * (g2 * g2))))) + ((g2 * q2) * ((g2 * s2) + (e * (tG * tG))))) + ((2 : ℝ) * ((ab * (G * g2)) * (p * tq)))) := ⟨_, rfl⟩
  obtain ⟨F, e_F⟩ : ∃ zz : ℝ, zz = ((h * F1) + (t * F2)) := ⟨_, rfl⟩
  have H1 := H h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub P0 va vb W0 wa wb pa pb p0 Q0 qa qb X nu V11 V22 p q g2 g q2 Sp m11 m22 c1 c2 c3 c4 c5 c6 tail a b e2 e1 Y F1 F2 M e s1 G tG s2 tq ab J F e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_P0 e_va e_vb e_W0 e_wa e_wb e_pa e_pb e_p0 e_Q0 e_qa e_qb e_X e_nu e_V11 e_V22 e_p e_q e_g2 e_g e_q2 e_Sp e_m11 e_m22 e_c1 e_c2 e_c3 e_c4 e_c5 e_c6 e_tail e_a e_b e_e2 e_e1 e_Y e_F1 e_F2 e_M e_e e_s1 e_G e_tG e_s2 e_tq e_ab e_J e_F
  have r0 := ch1_r0 Hm Hk ea eb e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_nu
  have r1 := ch1_r1 Hm Hk ea eb e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_hw e_mw e_mq e_y5 e_y4 e_P0 e_pa e_pb e_p0 e_p
  have r2 := ch1_r2 Hm Hk ea eb e_h2 e_w e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_Q0 e_qa e_qb e_q
  have r3 := ch1_r3 Hm Hk ea eb e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_hw e_mw e_mq e_P0 e_va e_vb e_V11
  have r4 := ch1_r4 Hm Hk ea eb e_h2 e_w e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_Sh e_hw e_mw e_mq e_W0 e_wa e_wb e_V22
  have r5 := ch1_r5 Hm Hk ea eb e_h2 e_w e_hp e_hm e_t2 e_S2 e_X
  have rD := ch1_D (r := r) (z := z) (X := X) (e1 := e1) (e2 := e2) e_hp e_hm e_t2 e_Sh e_nu0 e_P0 e_W0 e_p0 e_Q0 e_nu e_V11 e_V22 e_p e_q e_g2 e_g e_q2 e_Sp e_m11 e_m22 e_c1 e_c2 e_c3 e_c4 e_c5 e_c6 e_tail e_b e_Y e_F1 e_F2 e_F
  have rJ := ch1_J e_t2 e_q2 e_Sp e_s1 e_G e_tG e_s2 e_tq e_ab e_J
  exact ch1_core h0 h1 t0 t1 S0 hl1 hk1 hlk1 hl2 hk2 hlk2 Hm Hk ea eb hN r0 r1 r2 r3 r4 r5 rD rJ e_h2 e_q0 e_hp e_hm e_t2 e_g2 e_g e_Sp e_m11 e_a e_b e_e2 e_e1 e_M e_e H1.1 H1.2.1 H1.2.2

set_option maxHeartbeats 1000000 in
private theorem ch2_core {u2 B e qq gm1 gm a b g2 q0 nu p v w Wg q2 p2 m11 m22 e1 e2 F M1 M2 J x h u W E l1 k1 l2 k2 m k aa bb : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 2 / 5) (W0 : 0 ≤ W)
    (E0 : 0 ≤ E) (hl1 : 0 < l1) (hk1 : 0 < k1) (hlk1 : 1 ≤ l1 * k1) (hl2 : 0 < l2) (hk2 : 0 < k2) (hlk2 : 1 ≤ l2 * k2)
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (hbb0 : 0 ≤ bb) (hN : 0 < nF m k aa bb)
    (r0 : 16 * EHForm.q0 h * nF m k aa bb = (1 - h) ^ 3 * (u ^ 2 * nu))
    (r1 : 16 * EHForm.q0 h * nFa m k aa bb = -((1 - h) ^ 2 * (u * p)))
    (r2 : 16 * EHForm.q0 h * nFb m k aa bb = (1 - h) ^ 2 * (qq))
    (r3 : 16 * EHForm.q0 h * (nFaa m k aa bb * (aa ^ 2 - 1) + nFa m k aa bb * aa) = -(2 * (1 - h) ^ 2 * (v / 2)))
    (r4 : 16 * EHForm.q0 h * (nFbb m k aa bb * (1 - bb ^ 2) - nFb m k aa bb * bb) = -(2 * (1 - h) ^ 2 * (w / 2)))
    (r5 : 16 * EHForm.q0 h * nFab m aa bb = 2 * (1 - h) * (x))
    (rD : 2 * (4 * (u ^ 2 * nu) * ((v / 2 - u * e1) * (w / 2 - u ^ 2 * e2) - x ^ 2 * (gm * (u ^ 2 * Wg))) + (v / 2 - u * e1) * (u ^ 2 * Wg) * qq ^ 2 + (w / 2 - u ^ 2 * e2) * gm * (u * p) ^ 2 - 2 * x * (u * p) * qq * (gm * (u ^ 2 * Wg))) = u ^ 2 * (u * F + 56623104 * E))
    (rJ : 4 * (u ^ 2 * nu) ^ 2 * ((1 - 2 * (e * (u ^ 2 * Wg))) * (1 + 2 * (e * gm))) + 4 * (u ^ 2 * nu) * ((1 - 2 * (e * (u ^ 2 * Wg))) * a * gm * (u * p) + (1 + 2 * (e * gm)) * b * (u ^ 2 * Wg) * qq) + gm * (u * p) ^ 2 * (gm * (1 - 2 * (e * (u ^ 2 * Wg))) - e * (u ^ 2 * Wg) ^ 2) + (u ^ 2 * Wg) * qq ^ 2 * ((u ^ 2 * Wg) * (1 + 2 * (e * gm)) + e * gm ^ 2) + 2 * a * b * (gm * (u ^ 2 * Wg)) * (u * p) * qq = u ^ 2 * J)
    (e_u2 : u2 = (u * u))
    (e_B : B = (W * u2))
    (e_e : e = (E * u2))
    (e_gm1 : gm1 = ((-2 : ℝ) + (u * (E * ((u * (u + (-2 : ℝ))) + (1 : ℝ))))))
    (e_gm : gm = ((2 : ℝ) + (u * gm1)))
    (e_a : a = ((e * ((u * (-1 : ℝ)) + (1 : ℝ))) + (1 : ℝ)))
    (e_b : b = ((1 : ℝ) - (e * B)))
    (e_g2 : g2 = ((2 : ℝ) - (e * B)))
    (e_q0 : q0 = ((e * ((e * ((e * ((e * (-1 : ℝ)) + (4 : ℝ))) + (4 : ℝ))) + (-16 : ℝ))) + (16 : ℝ)))
    (e_Wg : Wg = (W * g2))
    (e_q2 : q2 = (qq * qq))
    (e_p2 : p2 = (p * p))
    (e_m11 : m11 = (((2 : ℝ) * (nu * v)) + (gm * p2)))
    (e_m22 : m22 = (((2 : ℝ) * (nu * w)) + (Wg * q2)))
    (e_e1 : e1 = ((2 : ℝ) * (a * ((l1 * (q0 * gm)) + (k1 * nu)))))
    (e_e2 : e2 = ((2 : ℝ) * (b * ((l2 * (q0 * Wg)) + (k2 * nu)))))
    (e_M1 : M1 = (m11 - ((4 : ℝ) * (nu * (u * e1)))))
    (e_M2 : M2 = (m22 - ((4 : ℝ) * (nu * (u2 * e2)))))
    (HM : 0 < M1 ∨ 0 < M2) (HJ : 0 < J) (HF : 0 < F + 141557760 * E ∨ 0 < u * F + 56623104 * E) : CritForm m k aa bb := by
  have he : 0 < 1 - h := by linarith only [h1]
  have hq := q0_pos h0 h1.le
  have hee : e = 1 - h := by rw [e_e, e_u2, eh]; ring
  have hq0 : q0 = EHForm.q0 h := by rw [e_q0, hee]; unfold EHForm.q0; ring
  have ea' : aa = a := by rw [ea, e_a, hee]; ring
  have eb' : bb = b := by rw [eb, e_b, hee, e_B, e_u2]; ring
  have hbb1 : bb ≤ 1 := by rw [eb]; linarith only [mul_nonneg he.le (mul_nonneg W0 (sq_nonneg u))]
  have haa : 1 ≤ aa := by rw [ea]; linarith only [mul_nonneg he.le (by linarith only [u1] : 0 ≤ 1 - u)]
  have hn : 0 < u ^ 2 * nu := by
    have h3 : 0 < (1 - h) ^ 3 * (u ^ 2 * nu) := by rw [← r0]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h3
  have hnu : 0 < nu := (mul_pos_iff_of_pos_left (by positivity)).mp hn
  have hgm : gm = (1 - u) * (1 + aa) := by rw [e_gm, e_gm1, ea, eh]; ring
  have hg : 0 ≤ gm := by rw [hgm]; exact mul_nonneg (by linarith only [u1]) (by linarith only [haa])
  have hWg : Wg = W * (1 + bb) := by rw [e_Wg, e_g2, eb, hee, e_B, e_u2]; ring
  have hWg0 : 0 ≤ Wg := by rw [hWg]; exact mul_nonneg W0 (by linarith only [hbb0])
  have hg1 : aa ^ 2 - 1 = (1 - h) * gm := by rw [hgm, ea]; ring
  have hg2 : 1 - bb ^ 2 = (1 - h) * (u ^ 2 * Wg) := by rw [hWg, eb]; ring
  have he1 : 0 ≤ e1 := by rw [e_e1, ← ea', hq0]; positivity
  have he2 : 0 ≤ e2 := by rw [e_e2, ← eb', hq0]; positivity
  refine crit_of_scaled he hq haa hbb0 hbb1 hn r0 r1 r2 r3 r4 r5 hg1 hg2
    (E1 := u * e1) (E2 := u ^ 2 * e2) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · have := amgm hq.le hg hnu.le hl1.le hk1.le hlk1
    have h4 : (u * e1) ^ 2 = 4 * aa ^ 2 * u ^ 2 * (l1 * (EHForm.q0 h * gm) + k1 * nu) ^ 2 := by
      rw [e_e1, ← ea', hq0]; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * aa ^ 2 * u ^ 2)
    linarith only [h5]
  · have := amgm hq.le hWg0 hnu.le hl2.le hk2.le hlk2
    have h4 : (u ^ 2 * e2) ^ 2 = 4 * bb ^ 2 * u ^ 4 * (l2 * (EHForm.q0 h * Wg) + k2 * nu) ^ 2 := by
      rw [e_e2, ← eb', hq0]; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * bb ^ 2 * u ^ 4)
    linarith only [h5]
  · refine HM.imp (fun h2 => ?_) (fun h2 => ?_)
    · have h3 := mul_pos (pow_pos u0 2) h2
      rw [e_M1, e_m11, e_p2] at h3
      linarith only [h3]
    · have h3 := mul_pos (pow_pos u0 2) h2
      rw [e_M2, e_m22, e_q2, e_u2] at h3
      linarith only [h3]
  · have h3 : 0 < u * F + 56623104 * E := by
      rcases HF with HF | HF
      · have h4 := mul_pos u0 HF
        nlinarith only [h4, mul_nonneg E0 (sub_nonneg.mpr u1)]
      · exact HF
    have h4 := mul_pos (pow_pos u0 2) h3
    rw [← rD] at h4
    linarith only [h4]
  · have h3 := mul_pos (pow_pos u0 2) HJ
    rw [← rJ, ← ea', ← eb', hee] at h3
    exact h3

set_option maxHeartbeats 4000000 in
private theorem ch2_crit {h u W E l1 k1 l2 k2 m k aa bb : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 2 / 5) (W0 : 0 ≤ W)
    (E0 : 0 ≤ E) (hl1 : 0 < l1) (hk1 : 0 < k1) (hlk1 : 1 ≤ l1 * k1) (hl2 : 0 < l2) (hk2 : 0 < k2) (hlk2 : 1 ≤ l2 * k2)
    (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2))
    (hbb0 : 0 ≤ bb) (hN : 0 < nF m k aa bb)
    (H : cell2R u W E l1 k1 l2 k2) : CritForm m k aa bb := by
  obtain ⟨u2, e_u2⟩ : ∃ zz : ℝ, zz = (u * u) := ⟨_, rfl⟩
  obtain ⟨B, e_B⟩ : ∃ zz : ℝ, zz = (W * u2) := ⟨_, rfl⟩
  obtain ⟨e, e_e⟩ : ∃ zz : ℝ, zz = (E * u2) := ⟨_, rfl⟩
  obtain ⟨Q0, e_Q0⟩ : ∃ zz : ℝ, zz = (384 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q1, e_Q1⟩ : ∃ zz : ℝ, zz = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-2 : ℝ)) + (2 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-1 : ℝ)) + ((u * (10 : ℝ)) + (-8 : ℝ)))) + ((u * (6 : ℝ)) + (-7 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (-16 : ℝ)) + (10 : ℝ)))) + ((u * (-30 : ℝ)) + (30 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (8 : ℝ)) + (-8 : ℝ)))) + ((u * (48 : ℝ)) + (-60 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-16 : ℝ)) + ((u * (-32 : ℝ)) + (8 : ℝ)))) + ((u * (-24 : ℝ)) + (104 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (32 : ℝ)) + (64 : ℝ)))) + ((u * (96 : ℝ)) + (-240 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))) := ⟨_, rfl⟩
  obtain ⟨R0, e_R0⟩ : ∃ zz : ℝ, zz = (64 : ℝ) := ⟨_, rfl⟩
  obtain ⟨R1, e_R1⟩ : ∃ zz : ℝ, zz = (((u * ((u * ((u * (-16 : ℝ)) + (-32 : ℝ))) + (336 : ℝ))) + (-256 : ℝ)) + (u * (E * ((e * ((e * ((e * ((u * ((u * ((u * (u + (-6 : ℝ))) + (13 : ℝ))) + (-12 : ℝ))) + (4 : ℝ))) + ((u * ((u * ((u * ((u * (-4 : ℝ)) + (22 : ℝ))) + (-42 : ℝ))) + (32 : ℝ))) + (-8 : ℝ)))) + (u * (u * ((u * ((u * (-4 : ℝ)) + (16 : ℝ))) + (-12 : ℝ)))))) + ((u * ((u * ((u * ((u * (16 : ℝ)) + (-40 : ℝ))) + (-56 : ℝ))) + (96 : ℝ))) + (-32 : ℝ)))))) := ⟨_, rfl⟩
  obtain ⟨qq1, e_qq1⟩ : ∃ zz : ℝ, zz = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-288 : ℝ)) + ((u * (-192 : ℝ)) + (192 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-6 : ℝ)) + (6 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-4 : ℝ)) + ((u * (30 : ℝ)) + (-24 : ℝ)))) + ((u * (12 : ℝ)) + (-14 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (-48 : ℝ)) + (30 : ℝ)))) + ((u * (-60 : ℝ)) + (60 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (24 : ℝ)) + (-24 : ℝ)))) + ((u * (96 : ℝ)) + (-120 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-64 : ℝ)) + ((u * (-96 : ℝ)) + (24 : ℝ)))) + ((u * (-48 : ℝ)) + (208 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (64 : ℝ)) + ((u * (96 : ℝ)) + (192 : ℝ)))) + ((u * (192 : ℝ)) + (-480 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))) := ⟨_, rfl⟩
  obtain ⟨qq, e_qq⟩ : ∃ zz : ℝ, zz = ((384 : ℝ) + (u * qq1)) := ⟨_, rfl⟩
  obtain ⟨Qu, e_Qu⟩ : ∃ zz : ℝ, zz = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (-2 : ℝ))) + ((u * ((u * (6 : ℝ)) + (-12 : ℝ))) + (6 : ℝ)))) + ((B * ((B * (10 : ℝ)) + (6 : ℝ))) + ((u * ((u * (-30 : ℝ)) + (48 : ℝ))) + (-18 : ℝ))))) + ((B * ((B * (-16 : ℝ)) + (-30 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-36 : ℝ))) + (-12 : ℝ))))) + ((B * ((B * (8 : ℝ)) + (48 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (-48 : ℝ))) + (72 : ℝ))))) + ((B * ((B * (-32 : ℝ)) + (-24 : ℝ))) + ((u * ((u * (96 : ℝ)) + (-144 : ℝ))) + (48 : ℝ))))) + ((B * ((B * (32 : ℝ)) + (96 : ℝ))) + ((u * (u * (-96 : ℝ))) + (96 : ℝ))))) + ((B * (-96 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨Ru, e_Ru⟩ : ∃ zz : ℝ, zz = ((e * ((e * ((e * ((e * ((u * ((u * ((u * (4 : ℝ)) + (-18 : ℝ))) + (26 : ℝ))) + (-12 : ℝ))) + ((u * ((u * ((u * (-16 : ℝ)) + (66 : ℝ))) + (-84 : ℝ))) + (32 : ℝ)))) + (u * ((u * ((u * (-16 : ℝ)) + (48 : ℝ))) + (-24 : ℝ))))) + ((u * ((u * ((u * (64 : ℝ)) + (-120 : ℝ))) + (-112 : ℝ))) + (96 : ℝ)))) + ((u * ((u * ((u * (-64 : ℝ)) + (-96 : ℝ))) + (672 : ℝ))) + (-256 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨nA21, e_nA21⟩ : ∃ zz : ℝ, zz = ((-576 : ℝ) + (u * ((W * (-192 : ℝ)) + (E * ((e * ((e * ((e * ((e * ((e * (B * ((u * (-12 : ℝ)) + (12 : ℝ)))) + ((B * ((u * (60 : ℝ)) + (-48 : ℝ))) + ((u * ((u * (-12 : ℝ)) + (36 : ℝ))) + (-26 : ℝ))))) + ((B * ((u * (-96 : ℝ)) + (36 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-132 : ℝ))) + (84 : ℝ))))) + ((B * ((u * (48 : ℝ)) + (48 : ℝ))) + ((u * ((u * (48 : ℝ)) + (-96 : ℝ))) + (24 : ℝ))))) + ((B * ((u * (-192 : ℝ)) + (144 : ℝ))) + ((u * ((u * (-192 : ℝ)) + (240 : ℝ))) + (112 : ℝ))))) + ((B * (u * (192 : ℝ))) + ((u * ((u * (192 : ℝ)) + (192 : ℝ))) + (-672 : ℝ)))))))) := ⟨_, rfl⟩
  obtain ⟨nA2, e_nA2⟩ : ∃ zz : ℝ, zz = ((576 : ℝ) + (u * nA21)) := ⟨_, rfl⟩
  obtain ⟨gm1, e_gm1⟩ : ∃ zz : ℝ, zz = ((-2 : ℝ) + (u * (E * ((u * (u + (-2 : ℝ))) + (1 : ℝ))))) := ⟨_, rfl⟩
  obtain ⟨gm, e_gm⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) + (u * gm1)) := ⟨_, rfl⟩
  obtain ⟨nBB, e_nBB⟩ : ∃ zz : ℝ, zz = ((e * ((e * ((e * ((e * ((e * ((e * (B * ((u * (12 : ℝ)) + (-12 : ℝ)))) + ((B * ((B * (12 : ℝ)) + ((u * (-60 : ℝ)) + (48 : ℝ)))) + ((u * (-12 : ℝ)) + (14 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + ((u * (96 : ℝ)) + (-60 : ℝ)))) + ((u * (60 : ℝ)) + (-60 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + ((u * (-48 : ℝ)) + (48 : ℝ)))) + ((u * (-96 : ℝ)) + (120 : ℝ))))) + ((B * ((B * (192 : ℝ)) + ((u * (192 : ℝ)) + (-48 : ℝ)))) + ((u * (48 : ℝ)) + (-208 : ℝ))))) + ((B * ((B * (-192 : ℝ)) + ((u * (-192 : ℝ)) + (-384 : ℝ)))) + ((u * (-192 : ℝ)) + (480 : ℝ))))) + ((B * (576 : ℝ)) + ((u * (192 : ℝ)) + (-192 : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨x, e_x⟩ : ∃ zz : ℝ, zz = ((e * ((e * ((e * ((e * ((e * ((e * ((B * (B * (3 : ℝ))) + ((u * ((u * (-3 : ℝ)) + (6 : ℝ))) + (-3 : ℝ)))) + ((B * ((B * (-15 : ℝ)) + (-6 : ℝ))) + ((u * ((u * (15 : ℝ)) + (-24 : ℝ))) + (9 : ℝ))))) + ((B * ((B * (24 : ℝ)) + (30 : ℝ))) + ((u * ((u * (-24 : ℝ)) + (18 : ℝ))) + (6 : ℝ))))) + ((B * ((B * (-12 : ℝ)) + (-48 : ℝ))) + ((u * ((u * (12 : ℝ)) + (24 : ℝ))) + (-36 : ℝ))))) + ((B * ((B * (48 : ℝ)) + (24 : ℝ))) + ((u * ((u * (-48 : ℝ)) + (72 : ℝ))) + (-24 : ℝ))))) + ((B * ((B * (-48 : ℝ)) + (-96 : ℝ))) + ((u * (u * (48 : ℝ))) + (-48 : ℝ))))) + ((B * (96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨a, e_a⟩ : ∃ zz : ℝ, zz = ((e * ((u * (-1 : ℝ)) + (1 : ℝ))) + (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨b, e_b⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) - (e * B)) := ⟨_, rfl⟩
  obtain ⟨g2, e_g2⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) - (e * B)) := ⟨_, rfl⟩
  obtain ⟨q0, e_q0⟩ : ∃ zz : ℝ, zz = ((e * ((e * ((e * ((e * (-1 : ℝ)) + (4 : ℝ))) + (4 : ℝ))) + (-16 : ℝ))) + (16 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨nu0, e_nu0⟩ : ∃ zz : ℝ, zz = ((288 : ℝ) - ((W * Q0) + (E * R0))) := ⟨_, rfl⟩
  obtain ⟨nu1, e_nu1⟩ : ∃ zz : ℝ, zz = ((-96 : ℝ) - ((W * Q1) + (E * R1))) := ⟨_, rfl⟩
  obtain ⟨nu, e_nu⟩ : ∃ zz : ℝ, zz = (nu0 + (u * nu1)) := ⟨_, rfl⟩
  obtain ⟨p1, e_p1⟩ : ∃ zz : ℝ, zz = ((-288 : ℝ) - ((W * Qu) + (E * Ru))) := ⟨_, rfl⟩
  obtain ⟨p, e_p⟩ : ∃ zz : ℝ, zz = ((576 : ℝ) + (u * p1)) := ⟨_, rfl⟩
  obtain ⟨v1, e_v1⟩ : ∃ zz : ℝ, zz = (((a * p) - (gm1 * nA2)) - ((2 : ℝ) * nA21)) := ⟨_, rfl⟩
  obtain ⟨v, e_v⟩ : ∃ zz : ℝ, zz = ((-1152 : ℝ) + (u * v1)) := ⟨_, rfl⟩
  obtain ⟨w1, e_w1⟩ : ∃ zz : ℝ, zz = (qq1 - (u * ((W * (g2 * nBB)) + (e * (W * qq))))) := ⟨_, rfl⟩
  obtain ⟨w, e_w⟩ : ∃ zz : ℝ, zz = ((384 : ℝ) + (u * w1)) := ⟨_, rfl⟩
  obtain ⟨Wg, e_Wg⟩ : ∃ zz : ℝ, zz = (W * g2) := ⟨_, rfl⟩
  obtain ⟨q2, e_q2⟩ : ∃ zz : ℝ, zz = (qq * qq) := ⟨_, rfl⟩
  obtain ⟨p2, e_p2⟩ : ∃ zz : ℝ, zz = (p * p) := ⟨_, rfl⟩
  obtain ⟨pq, e_pq⟩ : ∃ zz : ℝ, zz = (p * qq) := ⟨_, rfl⟩
  obtain ⟨gW, e_gW⟩ : ∃ zz : ℝ, zz = (gm * Wg) := ⟨_, rfl⟩
  obtain ⟨vw, e_vw⟩ : ∃ zz : ℝ, zz = (v * w) := ⟨_, rfl⟩
  obtain ⟨T, e_T⟩ : ∃ zz : ℝ, zz = (((((((((2 : ℝ) * (vw * nu1)) + ((2 : ℝ) * ((nu0 * w) * v1))) - ((2304 : ℝ) * (nu0 * w1))) + ((Wg * q2) * v1)) - ((2304 : ℝ) * (W * ((qq + (384 : ℝ)) * qq1)))) + ((1152 : ℝ) * (((W * e) * (W * u)) * q2))) + ((gm * p2) * w1)) + ((384 : ℝ) * ((p2 * gm1) + ((2 : ℝ) * ((p + (576 : ℝ)) * p1))))) := ⟨_, rfl⟩
  obtain ⟨m11, e_m11⟩ : ∃ zz : ℝ, zz = (((2 : ℝ) * (nu * v)) + (gm * p2)) := ⟨_, rfl⟩
  obtain ⟨m22, e_m22⟩ : ∃ zz : ℝ, zz = (((2 : ℝ) * (nu * w)) + (Wg * q2)) := ⟨_, rfl⟩
  obtain ⟨e1, e_e1⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) * (a * ((l1 * (q0 * gm)) + (k1 * nu)))) := ⟨_, rfl⟩
  obtain ⟨e2, e_e2⟩ : ∃ zz : ℝ, zz = ((2 : ℝ) * (b * ((l2 * (q0 * Wg)) + (k2 * nu)))) := ⟨_, rfl⟩
  obtain ⟨F, e_F⟩ : ∃ zz : ℝ, zz = ((((T - (gW * (((4 : ℝ) * (x * pq)) + ((8 : ℝ) * (u * (nu * (x * x))))))) - ((2 : ℝ) * (e1 * m22))) - ((2 : ℝ) * (u * (e2 * m11)))) + ((8 : ℝ) * (u2 * (nu * (e1 * e2))))) := ⟨_, rfl⟩
  obtain ⟨M1, e_M1⟩ : ∃ zz : ℝ, zz = (m11 - ((4 : ℝ) * (nu * (u * e1)))) := ⟨_, rfl⟩
  obtain ⟨M2, e_M2⟩ : ∃ zz : ℝ, zz = (m22 - ((4 : ℝ) * (nu * (u2 * e2)))) := ⟨_, rfl⟩
  obtain ⟨uW, e_uW⟩ : ∃ zz : ℝ, zz = (u2 * Wg) := ⟨_, rfl⟩
  obtain ⟨s1, e_s1⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) - ((2 : ℝ) * (e * uW))) := ⟨_, rfl⟩
  obtain ⟨s2, e_s2⟩ : ∃ zz : ℝ, zz = ((1 : ℝ) + ((2 : ℝ) * (e * gm))) := ⟨_, rfl⟩
  obtain ⟨gp, e_gp⟩ : ∃ zz : ℝ, zz = (gm * p2) := ⟨_, rfl⟩
  obtain ⟨Wq, e_Wq⟩ : ∃ zz : ℝ, zz = (Wg * q2) := ⟨_, rfl⟩
  obtain ⟨J, e_J⟩ : ∃ zz : ℝ, zz = ((((((4 : ℝ) * ((u2 * (nu * nu)) * (s1 * s2))) + ((4 : ℝ) * (nu * (((s1 * (a * gm)) * (u * p)) + ((s2 * (b * uW)) * qq))))) + (gp * ((gm * s1) - (e * (uW * uW))))) + (Wq * ((uW * s2) + (e * (gm * gm))))) + ((2 : ℝ) * (((a * b) * gW) * (u * pq)))) := ⟨_, rfl⟩
  have H1 := H u2 B e Q0 Q1 R0 R1 qq1 qq Qu Ru nA21 nA2 gm1 gm nBB x a b g2 q0 nu0 nu1 nu p1 p v1 v w1 w Wg q2 p2 pq gW vw T m11 m22 e1 e2 F M1 M2 uW s1 s2 gp Wq J e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_qq1 e_qq e_Qu e_Ru e_nA21 e_nA2 e_gm1 e_gm e_nBB e_x e_a e_b e_g2 e_q0 e_nu0 e_nu1 e_nu e_p1 e_p e_v1 e_v e_w1 e_w e_Wg e_q2 e_p2 e_pq e_gW e_vw e_T e_m11 e_m22 e_e1 e_e2 e_F e_M1 e_M2 e_uW e_s1 e_s2 e_gp e_Wq e_J
  have r0 := ch2_r0 Hm Hk eh ea eb e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_nu0 e_nu1 e_nu
  have r1 := ch2_r1 Hm Hk eh ea eb e_u2 e_B e_e e_Qu e_Ru e_p1 e_p
  have r2 := ch2_r2 Hm Hk eh ea eb e_u2 e_B e_e e_qq1 e_qq
  have r3 := ch2_r3 Hm Hk eh ea eb e_u2 e_B e_e e_Qu e_Ru e_nA21 e_nA2 e_gm1 e_a e_p1 e_p e_v1 e_v
  have r4 := ch2_r4 Hm Hk eh ea eb e_u2 e_B e_e e_qq1 e_qq e_nBB e_g2 e_w1 e_w
  have r5 := ch2_r5 Hm Hk eh ea eb e_u2 e_B e_e e_x
  have rD := ch2_D (x := x) (e1 := e1) (e2 := e2) e_u2 e_B e_Q0 e_R0 e_qq e_gm e_g2 e_nu0 e_nu e_p e_v e_w e_Wg e_q2 e_p2 e_pq e_gW e_vw e_T e_m11 e_m22 e_F
  have rJ := ch2_J e_u2 e_q2 e_p2 e_pq e_gW e_uW e_s1 e_s2 e_gp e_Wq e_J
  exact ch2_core h0 h1 u0 u1 W0 E0 hl1 hk1 hlk1 hl2 hk2 hlk2 Hm Hk eh ea eb hbb0 hN r0 r1 r2 r3 r4 r5 rD rJ e_u2 e_B e_e e_gm1 e_gm e_a e_b e_g2 e_q0 e_Wg e_q2 e_p2 e_m11 e_m22 e_e1 e_e2 e_M1 e_M2 H1.1 H1.2.1 H1.2.2

end

end BirkhoffGlobalSection.EHCheck

namespace BirkhoffGlobalSection.EHCheck

open F3

noncomputable section

private theorem noise {x : ℝ} {c h : Int} (hh : 0 ≤ h) (hx : |x * 16777216 - c| ≤ h) :
    ∃ d : ℝ, |d| ≤ 1 ∧ x * 16777216 = c + h * d := by
  rcases hh.eq_or_lt with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    rw [← h0] at hx; rw [Int.cast_zero] at hx; have := abs_nonpos_iff.mp hx; rw [mul_zero]; linarith
  · have h0' : (0 : ℝ) < h := by exact_mod_cast h0
    refine ⟨(x * 16777216 - c) / h, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos h0', div_le_one h0']; exact hx

private theorem half {x : ℝ} {c h : Int} (he : h % 2 = 0) (hx : |x * 16777216 - c| ≤ h) :
    |x * 16777216 - ((c - h / 2 : Int) : ℝ)| ≤ ((h / 2 : Int) : ℝ) ∨
      |x * 16777216 - ((c + h / 2 : Int) : ℝ)| ≤ ((h / 2 : Int) : ℝ) := by
  have e : h = 2 * (h / 2) := by omega
  have e' : (h : ℝ) = 2 * ((h / 2 : Int) : ℝ) := by exact_mod_cast e
  rw [abs_le] at hx
  rcases le_total (x * 16777216) c with hh | hh
  · left; rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hx.1, hx.2]
  · right; rw [abs_le]; push_cast at e' ⊢; constructor <;> linarith [hx.1, hx.2]

/-- A verified tree gives, at each point of its box, the conclusion of one of its leaves. -/
private theorem chk_sound {fN fO : F3 → F3 → F3 → Bool} {fP : F3 → F3 → F3 → F3 → F3 → F3 → F3 → Bool}
    {Q : ℝ → ℝ → ℝ → Prop}
    (hNO : ∀ {d1 d2 d3 : ℝ}, |d1| ≤ 1 → |d2| ≤ 1 → |d3| ≤ 1 → ∀ {A B C : F3} {x y z : ℝ}, Rep d1 d2 d3 A x →
      Rep d1 d2 d3 B y → Rep d1 d2 d3 C z → fN A B C = true ∨ fO A B C = true → Q x y z)
    (hP : ∀ {d1 d2 d3 : ℝ}, |d1| ≤ 1 → |d2| ≤ 1 → |d3| ≤ 1 → ∀ {A B C L1 K1 L2 K2 : F3} {x y z l1 k1 l2 k2 : ℝ},
      Rep d1 d2 d3 A x → Rep d1 d2 d3 B y → Rep d1 d2 d3 C z → Rep d1 d2 d3 L1 l1 → Rep d1 d2 d3 K1 k1 →
      Rep d1 d2 d3 L2 l2 → Rep d1 d2 d3 K2 k2 → 0 < l1 → 0 < k1 → 1 ≤ l1 * k1 → 0 < l2 → 0 < k2 → 1 ≤ l2 * k2 →
      fP A B C L1 K1 L2 K2 = true → Q x y z) (t : T) :
    ∀ a p b q c s : Int, 0 ≤ p → 0 ≤ q → 0 ≤ s → chk fN fO fP t a p b q c s = true → ∀ x y z : ℝ,
      |x * 16777216 - a| ≤ p → |y * 16777216 - b| ≤ q → |z * 16777216 - c| ≤ s → Q x y z := by
  have R : ∀ {a p b q c s : Int} {x y z : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ s → |x * 16777216 - a| ≤ p →
      |y * 16777216 - b| ≤ q → |z * 16777216 - c| ≤ s → ∃ d1 d2 d3 : ℝ, |d1| ≤ 1 ∧ |d2| ≤ 1 ∧ |d3| ≤ 1 ∧
        Rep d1 d2 d3 ⟨a, p, 0, 0, 0⟩ x ∧ Rep d1 d2 d3 ⟨b, 0, q, 0, 0⟩ y ∧ Rep d1 d2 d3 ⟨c, 0, 0, s, 0⟩ z := by
    intro a p b q c s x y z hp hq hs h1 h2 h3
    obtain ⟨d1, hd1, e1⟩ := noise hp h1
    obtain ⟨d2, hd2, e2⟩ := noise hq h2
    obtain ⟨d3, hd3, e3⟩ := noise hs h3
    refine ⟨d1, d2, d3, hd1, hd2, hd3, ?_, ?_, ?_⟩
    · unfold F3.Rep; rw [e1]; simp
    · unfold F3.Rep; rw [e2]; simp
    · unfold F3.Rep; rw [e3]; simp
  induction t with
  | X l r ihl ihr =>
    intro a p b q c s hp hq hs hok x y z h1 h2 h3
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨he, ha, hb⟩ := hok
    rcases half he h1 with h | h
    · exact ihl _ _ _ _ _ _ (by omega) hq hs ha x y z h h2 h3
    · exact ihr _ _ _ _ _ _ (by omega) hq hs hb x y z h h2 h3
  | Y l r ihl ihr =>
    intro a p b q c s hp hq hs hok x y z h1 h2 h3
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨he, ha, hb⟩ := hok
    rcases half he h2 with h | h
    · exact ihl _ _ _ _ _ _ hp (by omega) hs ha x y z h1 h h3
    · exact ihr _ _ _ _ _ _ hp (by omega) hs hb x y z h1 h h3
  | Z l r ihl ihr =>
    intro a p b q c s hp hq hs hok x y z h1 h2 h3
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨he, ha, hb⟩ := hok
    rcases half he h3 with h | h
    · exact ihl _ _ _ _ _ _ hp hq (by omega) ha x y z h1 h2 h
    · exact ihr _ _ _ _ _ _ hp hq (by omega) hb x y z h1 h2 h
  | N =>
    intro a p b q c s hp hq hs hok x y z h1 h2 h3
    obtain ⟨d1, d2, d3, hd1, hd2, hd3, r1, r2, r3⟩ := R hp hq hs h1 h2 h3
    exact hNO hd1 hd2 hd3 r1 r2 r3 (Or.inl hok)
  | O =>
    intro a p b q c s hp hq hs hok x y z h1 h2 h3
    obtain ⟨d1, d2, d3, hd1, hd2, hd3, r1, r2, r3⟩ := R hp hq hs h1 h2 h3
    exact hNO hd1 hd2 hd3 r1 r2 r3 (Or.inr hok)
  | P l1 l2 =>
    intro a p b q c s hp hq hs hok x y z h1 h2 h3
    obtain ⟨d1, d2, d3, hd1, hd2, hd3, r1, r2, r3⟩ := R hp hq hs h1 h2 h3
    unfold chk at hok
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok
    obtain ⟨⟨c1, c2⟩, c3⟩ := hok
    obtain ⟨x1, y1, p1, p2, p3, p4, p5⟩ := lam_sound (d1 := d1) (d2 := d2) (d3 := d3) c1
    obtain ⟨x2, y2, s1, s2, s3, s4, s5⟩ := lam_sound (d1 := d1) (d2 := d2) (d3 := d3) c2
    exact hP hd1 hd2 hd3 r1 r2 r3 p4 p5 s4 s5 p1 p2 p3 s1 s2 s3 c3

/-- Conclusion at a point of the first chart. -/
private def Good1 (h t S : ℝ) : Prop :=
  5 < 4 * S + t * t ∨ (4 / 5 ≤ h ∧ 17 / 20 ≤ t ∧ 3 / 5 ≤ S * (t * t)) ∨ nu1R h t S ∨
    ∃ l1 k1 l2 k2 : ℝ, 0 < l1 ∧ 0 < k1 ∧ 1 ≤ l1 * k1 ∧ 0 < l2 ∧ 0 < k2 ∧ 1 ≤ l2 * k2 ∧ cell1R h t S l1 k1 l2 k2

/-- Conclusion at a point of the second chart. -/
private def Good2 (u W E : ℝ) : Prop :=
  1 < 5 * (E * (u * u)) ∨ nu2R u W E ∨
    ∃ l1 k1 l2 k2 : ℝ, 0 < l1 ∧ 0 < k1 ∧ 1 ≤ l1 * k1 ∧ 0 < l2 ∧ 0 < k2 ∧ 1 ≤ l2 * k2 ∧ cell2R u W E l1 k1 l2 k2

private theorem box1 {T : T} (hT : chk1 T 8388608 8388608 8388608 8388608 10485760 10485760 = true) {h t S : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1) (S0 : 0 ≤ S) (S1 : S ≤ 5 / 4) : Good1 h t S := by
  refine chk_sound (Q := fun h t S => 0 ≤ h → 0 < t → Good1 h t S) ?_ ?_ T _ _ _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) hT h t S ?_ ?_ ?_ h0 t0
  · intro d1 d2 d3 hd1 hd2 hd3 A B C x y z r1 r2 r3 hok h0 t0
    rcases hok with hok | hok
    · exact Or.inr (Or.inr (Or.inl (nu1_sound hd1 hd2 hd3 r1 r2 r3 hok)))
    · unfold out1 at hok
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
      rcases hok with hok | ⟨c1, c2, c3⟩
      · left
        have := pos_sound hd1 hd2 hd3 (rep_add (rep_ac (-5) (rep_isc 4 r3)) (rep_mul hd1 hd2 hd3 r2 r2)) hok
        push_cast at this; linarith
      · right; left
        have q1 := nn_sound hd1 hd2 hd3 (rep_ac (-4) (rep_isc 5 r1)) c1
        have q2 := nn_sound hd1 hd2 hd3 (rep_ac (-17) (rep_isc 20 r2)) c2
        have q3 := nn_sound hd1 hd2 hd3
          (rep_ac (-3) (rep_isc 5 (rep_mul hd1 hd2 hd3 r3 (rep_mul hd1 hd2 hd3 r2 r2)))) c3
        push_cast at q1 q2 q3
        exact ⟨by linarith, by linarith, by linarith⟩
  · intro d1 d2 d3 hd1 hd2 hd3 A B C L1 K1 L2 K2 x y z l1 k1 l2 k2 r1 r2 r3 r4 r5 r6 r7 p1 p2 p3 p4 p5 p6 hok h0 t0
    exact Or.inr (Or.inr (Or.inr ⟨l1, k1, l2, k2, p1, p2, p3, p4, p5, p6,
      cell1_sound hd1 hd2 hd3 r1 r2 r3 r4 r5 r6 r7 h0 t0 hok⟩))
  all_goals rw [abs_le]; push_cast; constructor <;> linarith

private theorem box2 {T : T} (hT : chk2 T 3358720 3358720 8388608 8388608 83886080 83886080 = true) {u W E : ℝ} (u0 : 0 ≤ u)
    (u1 : u ≤ 2 / 5) (W0 : 0 ≤ W) (W1 : W ≤ 1) (E0 : 0 ≤ E) (E1 : E ≤ 10) : Good2 u W E := by
  refine chk_sound (Q := fun u W E => Good2 u W E) ?_ ?_ T _ _ _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) hT u W E ?_ ?_ ?_
  · intro d1 d2 d3 hd1 hd2 hd3 A B C x y z r1 r2 r3 hok
    rcases hok with hok | hok
    · exact Or.inr (Or.inl (nu2_sound hd1 hd2 hd3 r1 r2 r3 hok))
    · have := pos_sound hd1 hd2 hd3 (rep_ac (-1) (rep_isc 5 (rep_mul hd1 hd2 hd3 r3 (rep_mul hd1 hd2 hd3 r1 r1)))) hok
      push_cast at this; exact Or.inl (by linarith)
  · intro d1 d2 d3 hd1 hd2 hd3 A B C L1 K1 L2 K2 x y z l1 k1 l2 k2 r1 r2 r3 r4 r5 r6 r7 p1 p2 p3 p4 p5 p6 hok
    exact Or.inr (Or.inr ⟨l1, k1, l2, k2, p1, p2, p3, p4, p5, p6, cell2_sound hd1 hd2 hd3 r1 r2 r3 r4 r5 r6 r7 hok⟩)
  all_goals rw [abs_le]; push_cast; constructor <;> linarith

end

end BirkhoffGlobalSection.EHCheck

/-!
# Two polynomial bounds near the second saddle
-/

namespace BirkhoffGlobalSection.EHBd

private theorem q_bound {u B e : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 2 / 5) (B0 : 0 ≤ B) (B1 : B ≤ 3 / 20) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 5) :
    288 - 96 * u ≤ -96*B^2 + B*(96 - 96*u) + e^6*(-2*B^2*u + 2*B^2 + 2*u^3 - 6*u^2 + 6*u - 2)
      + e^5*(-B^3 + 10*B^2*u - 8*B^2 + 6*B*u - 7*B - 10*u^3 + 24*u^2 - 18*u + 4)
      + e^4*(4*B^3 - 16*B^2*u + 10*B^2 - 30*B*u + 30*B + 16*u^3 - 18*u^2 - 12*u + 16)
      + e^3*(4*B^3 + 8*B^2*u - 8*B^2 + 48*B*u - 60*B - 8*u^3 - 24*u^2 + 72*u - 32)
      + e^2*(-16*B^3 - 32*B^2*u + 8*B^2 - 24*B*u + 104*B + 32*u^3 - 72*u^2 + 48*u - 32)
      + e*(16*B^3 + 32*B^2*u + 64*B^2 + 96*B*u - 240*B - 32*u^3 + 96*u - 128) + 96*u^2 - 192*u + 384 := by
  have k : ∀ {n : ℕ} {c L : ℝ}, 0 ≤ L → -L ≤ c → -(L * (1 / 5) ^ n) ≤ e ^ n * c := by
    intro n c L hL hc
    have h1 : e ^ n ≤ (1 / 5) ^ n := pow_le_pow_left₀ e0 e1 n
    have h2 := mul_le_mul_of_nonneg_left hc (pow_nonneg e0 n)
    have h3 := mul_le_mul_of_nonneg_left h1 hL
    linarith
  have uB0 := mul_nonneg u0 B0
  have uB1 : u * B ≤ 3 / 50 := by nlinarith
  have uu0 := mul_nonneg u0 u0
  have uu1 : u * u ≤ 4 / 25 := by nlinarith
  have BB0 := mul_nonneg B0 B0
  have BB1 : B * B ≤ 9 / 400 := by nlinarith
  have uuu0 := mul_nonneg uu0 u0
  have uuu1 : u * u * u ≤ 8 / 125 := by nlinarith
  have BBB0 := mul_nonneg BB0 B0
  have BBB1 : B * B * B ≤ 27 / 8000 := by nlinarith
  have uBB0 := mul_nonneg uB0 B0
  have uBB1 : u * B * B ≤ 9 / 1000 := by nlinarith
  have h6 := k (n := 6) (c := -2*B^2*u + 2*B^2 + 2*u^3 - 6*u^2 + 6*u - 2) (by norm_num : (0 : ℝ) ≤ 4) (by nlinarith)
  have h5 := k (n := 5) (c := -B^3 + 10*B^2*u - 8*B^2 + 6*B*u - 7*B - 10*u^3 + 24*u^2 - 18*u + 4)
    (by norm_num : (0 : ℝ) ≤ 20) (by nlinarith)
  have h4 := k (n := 4) (c := 4*B^3 - 16*B^2*u + 10*B^2 - 30*B*u + 30*B + 16*u^3 - 18*u^2 - 12*u + 16)
    (by norm_num : (0 : ℝ) ≤ 20) (by nlinarith)
  have h3 := k (n := 3) (c := 4*B^3 + 8*B^2*u - 8*B^2 + 48*B*u - 60*B - 8*u^3 - 24*u^2 + 72*u - 32)
    (by norm_num : (0 : ℝ) ≤ 60) (by nlinarith)
  have h2 := k (n := 2) (c := -16*B^3 - 32*B^2*u + 8*B^2 - 24*B*u + 104*B + 32*u^3 - 72*u^2 + 48*u - 32)
    (by norm_num : (0 : ℝ) ≤ 60) (by nlinarith)
  have h1 := k (n := 1) (c := 16*B^3 + 32*B^2*u + 64*B^2 + 96*B*u - 240*B - 32*u^3 + 96*u - 128)
    (by norm_num : (0 : ℝ) ≤ 170) (by nlinarith)
  norm_num at h1 h2 h3 h4 h5 h6
  nlinarith

/-- The other coefficient. -/
private def rR (u e : ℝ) : ℝ := e^4*(u^4 - 6*u^3 + 13*u^2 - 12*u + 4) + e^3*(-4*u^4 + 22*u^3 - 42*u^2 + 32*u - 8)
  + e^2*(-4*u^4 + 16*u^3 - 12*u^2) + e*(16*u^4 - 40*u^3 - 56*u^2 + 96*u - 32) - 16*u^4 - 32*u^3 + 336*u^2 - 256*u + 64

private theorem r_low {u e : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 2 / 5) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 5) :
    64 - 256 * u + 336 * u ^ 2 - 32 * u ^ 3 - 16 * u ^ 4 - 34 / 5 + (96 * u - 56 * u ^ 2 - 40 * u ^ 3) * e ≤ rR u e := by
  have k : ∀ {n : ℕ} {c L : ℝ}, 0 ≤ L → -L ≤ c → -(L * (1 / 5) ^ n) ≤ e ^ n * c := by
    intro n c L hL hc
    have h1 : e ^ n ≤ (1 / 5) ^ n := pow_le_pow_left₀ e0 e1 n
    have h2 := mul_le_mul_of_nonneg_left hc (pow_nonneg e0 n)
    have h3 := mul_le_mul_of_nonneg_left h1 hL
    linarith
  have uu0 := mul_nonneg u0 u0
  have uu1 : u * u ≤ 4 / 25 := by nlinarith
  have uuu0 := mul_nonneg uu0 u0
  have uuu1 : u * u * u ≤ 8 / 125 := by nlinarith
  have u40 := mul_nonneg uuu0 u0
  have u41 : u * u * u * u ≤ 16 / 625 := by nlinarith
  have h4 : 0 ≤ e ^ 4 * (u^4 - 6*u^3 + 13*u^2 - 12*u + 4) := by
    have : u^4 - 6*u^3 + 13*u^2 - 12*u + 4 = ((1 - u) * (2 - u)) ^ 2 := by ring
    rw [this]; positivity
  have h3 := k (n := 3) (c := -4*u^4 + 22*u^3 - 42*u^2 + 32*u - 8) (by norm_num : (0 : ℝ) ≤ 8) (by nlinarith)
  have h2 := k (n := 2) (c := -4*u^4 + 16*u^3 - 12*u^2) (by norm_num : (0 : ℝ) ≤ 2) (by nlinarith)
  have h1 : 0 ≤ e * (16 * u ^ 4) := by positivity
  norm_num at h2 h3
  unfold rR
  nlinarith

private theorem r_pos {u e : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 2 / 5) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 5) : 0 < rR u e := by
  have h := r_low u0 u1 e0 e1
  have h1 : 0 ≤ (96 * u - 56 * u ^ 2 - 40 * u ^ 3) * e := by
    refine mul_nonneg ?_ e0
    have : 96 * u - 56 * u ^ 2 - 40 * u ^ 3 = u * (96 - 56 * u - 40 * u ^ 2) := by ring
    rw [this]; exact mul_nonneg u0 (by nlinarith)
  have h2 : 0 < 64 - 256 * u + 336 * u ^ 2 - 32 * u ^ 3 - 16 * u ^ 4 - 34 / 5 := by
    have h3 : 32 * u ^ 3 ≤ 64 / 5 * u ^ 2 := by nlinarith [mul_nonneg u0 u0]
    have h4 : 16 * u ^ 4 ≤ 64 / 25 * u ^ 2 := by nlinarith [mul_nonneg u0 u0, mul_nonneg (mul_nonneg u0 u0) (mul_nonneg u0 u0)]
    nlinarith [sq_nonneg (u - 2 / 5)]
  linarith

private theorem r_bound {u e : ℝ} (u0 : 0 ≤ u) (hu : 50 * u ^ 2 ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 5) :
    288 - 96 * u < 10 * rR u e := by
  have u1 : u ≤ 1 / 7 := by nlinarith
  have h := r_low u0 (by linarith) e0 e1
  have h1 : 0 ≤ (96 * u - 56 * u ^ 2 - 40 * u ^ 3) * e := by
    refine mul_nonneg ?_ e0
    have : 96 * u - 56 * u ^ 2 - 40 * u ^ 3 = u * (96 - 56 * u - 40 * u ^ 2) := by ring
    rw [this]; exact mul_nonneg u0 (by nlinarith)
  have h3 : 32 * u ^ 3 ≤ 32 / 7 * u ^ 2 := by nlinarith [mul_nonneg u0 u0]
  have h4 : 16 * u ^ 4 ≤ 16 / 50 * u ^ 2 := by nlinarith [mul_nonneg u0 u0]
  nlinarith

end BirkhoffGlobalSection.EHBd

namespace BirkhoffGlobalSection.EHCheck

open EHDer EHForm EHRed EHAlg

noncomputable section

private theorem nu1_link {h t S m k aa bb : ℝ} (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ea : aa = 1 + (1 - h) * S * t ^ 2) (eb : bb = h + (1 - h) * t) :
    ∃ n : ℝ, 16 * EHForm.q0 h * nF m k aa bb = (1 - h) ^ 3 * (t ^ 2 * n) ∧ (nu1R h t S → n < 0) := by
  obtain ⟨h2, e_h2⟩ : ∃ zz : ℝ, zz = (h * h) := ⟨_, rfl⟩
  obtain ⟨w, e_w⟩ : ∃ zz : ℝ, zz = ((h2 * (h2 - (2 : ℝ))) + (17 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨r, e_r⟩ : ∃ zz : ℝ, zz = ((h2 * (h2 - (2 : ℝ))) + (49 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨q0, e_q0⟩ : ∃ zz : ℝ, zz = ((7 : ℝ) + (h2 * ((10 : ℝ) - h2))) := ⟨_, rfl⟩
  obtain ⟨hp, e_hp⟩ : ∃ zz : ℝ, zz = (h + (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨hm, e_hm⟩ : ∃ zz : ℝ, zz = (h - (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨t2, e_t2⟩ : ∃ zz : ℝ, zz = (t * t) := ⟨_, rfl⟩
  obtain ⟨S2, e_S2⟩ : ∃ zz : ℝ, zz = (S * S) := ⟨_, rfl⟩
  obtain ⟨S3, e_S3⟩ : ∃ zz : ℝ, zz = (S2 * S) := ⟨_, rfl⟩
  obtain ⟨z, e_z⟩ : ∃ zz : ℝ, zz = ((h2 * ((26 : ℝ) - h2)) + (119 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨u7, e_u7⟩ : ∃ zz : ℝ, zz = ((h2 * ((18 : ℝ) - h2)) + (31 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Sh, e_Sh⟩ : ∃ zz : ℝ, zz = (S * hp) := ⟨_, rfl⟩
  obtain ⟨hw, e_hw⟩ : ∃ zz : ℝ, zz = (h2 * w) := ⟨_, rfl⟩
  obtain ⟨mw, e_mw⟩ : ∃ zz : ℝ, zz = (hm * w) := ⟨_, rfl⟩
  obtain ⟨mq, e_mq⟩ : ∃ zz : ℝ, zz = (hm * q0) := ⟨_, rfl⟩
  obtain ⟨y5, e_y5⟩ : ∃ zz : ℝ, zz = (hp * ((h2 * (((5 : ℝ) * h2) - (34 : ℝ))) + (77 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨y4, e_y4⟩ : ∃ zz : ℝ, zz = ((h2 * ((h2 * (h2 - (4 : ℝ))) + (37 : ℝ))) + (14 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨nu0, e_nu0⟩ : ∃ zz : ℝ, zz = (hp * (z - ((2 : ℝ) * (Sh * r)))) := ⟨_, rfl⟩
  obtain ⟨nua, e_nua⟩ : ∃ zz : ℝ, zz = (((2 : ℝ) * (((3 : ℝ) * (Sh * w)) - u7)) + (t2 * (((2 : ℝ) * (S * (((3 : ℝ) * (S * w)) + mw))) - ((2 : ℝ) * (t2 * (S3 * mw)))))) := ⟨_, rfl⟩
  obtain ⟨nub, e_nub⟩ : ∃ zz : ℝ, zz = (((mq - (S2 * y5)) - ((6 : ℝ) * (S * hw))) + (t2 * (((2 : ℝ) * (S3 * y4)) - (t2 * (S2 * (S2 * mq)))))) := ⟨_, rfl⟩
  obtain ⟨nu, e_nu⟩ : ∃ zz : ℝ, zz = (nu0 + (t * ((h * nua) + (t * nub)))) := ⟨_, rfl⟩
  exact ⟨nu, ch1_r0 Hm Hk ea eb e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_nu, fun H => H h2 w r q0 hp hm t2 S2 S3 z u7 Sh hw mw mq y5 y4 nu0 nua nub nu e_h2 e_w e_r e_q0 e_hp e_hm e_t2 e_S2 e_S3 e_z e_u7 e_Sh e_hw e_mw e_mq e_y5 e_y4 e_nu0 e_nua e_nub e_nu⟩

private theorem nu2_link {h u W E m k aa bb : ℝ} (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (eh : h = 1 - E * u ^ 2) (ea : aa = 1 + (1 - h) * (1 - u)) (eb : bb = 1 - (1 - h) * (W * u ^ 2)) :
    ∃ n : ℝ, 16 * EHForm.q0 h * nF m k aa bb = (1 - h) ^ 3 * (u ^ 2 * n) ∧ (nu2R u W E → n < 0) := by
  obtain ⟨u2, e_u2⟩ : ∃ zz : ℝ, zz = (u * u) := ⟨_, rfl⟩
  obtain ⟨B, e_B⟩ : ∃ zz : ℝ, zz = (W * u2) := ⟨_, rfl⟩
  obtain ⟨e, e_e⟩ : ∃ zz : ℝ, zz = (E * u2) := ⟨_, rfl⟩
  obtain ⟨Q0, e_Q0⟩ : ∃ zz : ℝ, zz = (384 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q1, e_Q1⟩ : ∃ zz : ℝ, zz = (((u * (96 : ℝ)) + (-192 : ℝ)) + (u * ((W * ((B * (-96 : ℝ)) + ((u * (-96 : ℝ)) + (96 : ℝ)))) + (E * ((e * ((e * ((e * ((e * ((e * ((B * (B * ((u * (-2 : ℝ)) + (2 : ℝ)))) + ((u * ((u * ((u * (2 : ℝ)) + (-6 : ℝ))) + (6 : ℝ))) + (-2 : ℝ)))) + ((B * ((B * ((B * (-1 : ℝ)) + ((u * (10 : ℝ)) + (-8 : ℝ)))) + ((u * (6 : ℝ)) + (-7 : ℝ)))) + ((u * ((u * ((u * (-10 : ℝ)) + (24 : ℝ))) + (-18 : ℝ))) + (4 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (-16 : ℝ)) + (10 : ℝ)))) + ((u * (-30 : ℝ)) + (30 : ℝ)))) + ((u * ((u * ((u * (16 : ℝ)) + (-18 : ℝ))) + (-12 : ℝ))) + (16 : ℝ))))) + ((B * ((B * ((B * (4 : ℝ)) + ((u * (8 : ℝ)) + (-8 : ℝ)))) + ((u * (48 : ℝ)) + (-60 : ℝ)))) + ((u * ((u * ((u * (-8 : ℝ)) + (-24 : ℝ))) + (72 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (-16 : ℝ)) + ((u * (-32 : ℝ)) + (8 : ℝ)))) + ((u * (-24 : ℝ)) + (104 : ℝ)))) + ((u * ((u * ((u * (32 : ℝ)) + (-72 : ℝ))) + (48 : ℝ))) + (-32 : ℝ))))) + ((B * ((B * ((B * (16 : ℝ)) + ((u * (32 : ℝ)) + (64 : ℝ)))) + ((u * (96 : ℝ)) + (-240 : ℝ)))) + ((u * ((u * (u * (-32 : ℝ))) + (96 : ℝ))) + (-128 : ℝ)))))))) := ⟨_, rfl⟩
  obtain ⟨R0, e_R0⟩ : ∃ zz : ℝ, zz = (64 : ℝ) := ⟨_, rfl⟩
  obtain ⟨R1, e_R1⟩ : ∃ zz : ℝ, zz = (((u * ((u * ((u * (-16 : ℝ)) + (-32 : ℝ))) + (336 : ℝ))) + (-256 : ℝ)) + (u * (E * ((e * ((e * ((e * ((u * ((u * ((u * (u + (-6 : ℝ))) + (13 : ℝ))) + (-12 : ℝ))) + (4 : ℝ))) + ((u * ((u * ((u * ((u * (-4 : ℝ)) + (22 : ℝ))) + (-42 : ℝ))) + (32 : ℝ))) + (-8 : ℝ)))) + (u * (u * ((u * ((u * (-4 : ℝ)) + (16 : ℝ))) + (-12 : ℝ)))))) + ((u * ((u * ((u * ((u * (16 : ℝ)) + (-40 : ℝ))) + (-56 : ℝ))) + (96 : ℝ))) + (-32 : ℝ)))))) := ⟨_, rfl⟩
  obtain ⟨nu0, e_nu0⟩ : ∃ zz : ℝ, zz = ((288 : ℝ) - ((W * Q0) + (E * R0))) := ⟨_, rfl⟩
  obtain ⟨nu1, e_nu1⟩ : ∃ zz : ℝ, zz = ((-96 : ℝ) - ((W * Q1) + (E * R1))) := ⟨_, rfl⟩
  obtain ⟨nu, e_nu⟩ : ∃ zz : ℝ, zz = (nu0 + (u * nu1)) := ⟨_, rfl⟩
  exact ⟨nu, ch2_r0 Hm Hk eh ea eb e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_nu0 e_nu1 e_nu, fun H => H u2 B e Q0 Q1 R0 R1 nu0 nu1 nu e_u2 e_B e_e e_Q0 e_Q1 e_R0 e_R1 e_nu0 e_nu1 e_nu⟩

private theorem crit_chart2 {T : T} (hT : chk2 T 3358720 3358720 8388608 8388608 83886080 83886080 = true) {h m k a b : ℝ}
    (h0 : 4 / 5 ≤ h) (h1 : h < 1) (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (ha : a ≤ 1 + (1 - h)) (ha' : 1 + (1 - h) * (3 / 5) ≤ a) (hb : 1 - (1 - h) * (3 / 20) ≤ b) (hb1 : b ≤ 1)
    (hN : 0 < nF m k a b) : CritForm m k a b := by
  have he : 0 < 1 - h := by linarith
  have hq := q0_pos (by linarith) h1.le
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - (a - 1) / (1 - h) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (1 - b) / (1 - h) := ⟨_, rfl⟩
  have ea : a = 1 + (1 - h) * (1 - u) := by rw [hu]; field_simp; ring
  have eb : b = 1 - (1 - h) * B := by rw [hB]; field_simp; ring
  have u0 : 0 ≤ u := by
    rw [ea] at ha; by_contra hh; push Not at hh; nlinarith
  have u1 : u ≤ 2 / 5 := by
    rw [ea] at ha'; by_contra hh; push Not at hh; nlinarith
  have B0 : 0 ≤ B := by rw [hB]; exact div_nonneg (by linarith) he.le
  have B1 : B ≤ 3 / 20 := by
    rw [eb] at hb; by_contra hh; push Not at hh; nlinarith
  have hqb := EHBd.q_bound u0 u1 B0 B1 he.le (by linarith : 1 - h ≤ 1 / 5)
  have hrp := EHBd.r_pos u0 u1 he.le (by linarith : 1 - h ≤ 1 / 5)
  have key : 16 * EHForm.q0 h * nF m k a b ≤ (1 - h) ^ 3 * ((288 - 96 * u) * (u ^ 2 - B) - (1 - h) * EHBd.rR u (1 - h)) := by
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqb B0) (pow_nonneg he.le 3)
    refine le_of_eq_of_le ?_ (sub_le_sub_left h5 ((1 - h) ^ 3 * ((288 - 96 * u) * u ^ 2 - (1 - h) * EHBd.rR u (1 - h))) |>.trans_eq ?_)
    · unfold EHForm.q0 EHForm.ww at Hm
      unfold EHForm.q0 EHForm.kq at Hk
      rw [ea, eb]
      unfold EHForm.q0 nF EHBd.rR
      linear_combination (16 * (-(1 - (1 - h) * B) + ((1 + (1 - h) * (1 - u)) ^ 3 * (1 - (1 - h) * B) - (1 + (1 - h) * (1 - u)) * (1 - (1 - h) * B) ^ 3) / 8)) * Hm + (-8 * ((1 + (1 - h) * (1 - u)) ^ 2 - (1 - (1 - h) * B) ^ 2)) * Hk
    · ring
  have h6 : 0 < (288 - 96 * u) * (u ^ 2 - B) - (1 - h) * EHBd.rR u (1 - h) := by
    have : 0 < 16 * EHForm.q0 h * nF m k a b := by positivity
    exact (mul_pos_iff_of_pos_left (pow_pos he 3)).mp (this.trans_le key)
  have h7 := mul_pos he hrp
  have h8 : B < u ^ 2 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg (by linarith : 0 ≤ 288 - 96 * u) (sub_nonneg.mpr hh)]
  have hu0 : 0 < u := by
    rcases u0.eq_or_lt with h' | h'
    · rw [← h'] at h8; nlinarith
    · exact h'
  have hu2 := pow_pos hu0 2
  have hE : 1 - h ≤ 10 * u ^ 2 := by
    by_contra hh; push Not at hh
    have := EHBd.r_bound u0 (by linarith) he.le (by linarith : 1 - h ≤ 1 / 5)
    have h9 := mul_lt_mul_of_pos_left this he
    have h10 : (288 - 96 * u) * (u ^ 2 - B) ≤ (288 - 96 * u) * ((1 - h) / 10) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have eW : B = B / u ^ 2 * u ^ 2 := by field_simp
  have eE : 1 - h = (1 - h) / u ^ 2 * u ^ 2 := by field_simp
  have hW0 : 0 ≤ B / u ^ 2 := by positivity
  have hE0 : 0 ≤ (1 - h) / u ^ 2 := by positivity
  have eh : h = 1 - (1 - h) / u ^ 2 * u ^ 2 := by linarith
  have eb' : b = 1 - (1 - h) * (B / u ^ 2 * u ^ 2) := by rw [← eW]; exact eb
  rcases box2 hT u0 u1 hW0 ((div_le_one hu2).mpr h8.le) hE0 ((div_le_iff₀ hu2).mpr hE) with h' | h' | h'
  · rw [← sq, ← eE] at h'; linarith
  · obtain ⟨n, hn1, hn2⟩ := nu2_link Hm Hk eh ea eb'
    have h2 : (1 - h) ^ 3 * (u ^ 2 * n) < 0 := mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hu2 (hn2 h'))
    have h1 : 0 < 16 * EHForm.q0 h * nF m k a b := by positivity
    rw [← hn1] at h2; linarith
  · obtain ⟨l1, k1, l2, k2, p1, p2, p3, p4, p5, p6, H⟩ := h'
    exact ch2_crit (by linarith) h1 hu0 u1 hW0 hE0 p1 p2 p3 p4 p5 p6 Hm Hk eh ea eb' (by linarith only [hb, h0]) hN H

private theorem crit_all {T1 T2 : T} (hT1 : chk1 T1 8388608 8388608 8388608 8388608 10485760 10485760 = true)
    (hT2 : chk2 T2 3358720 3358720 8388608 8388608 83886080 83886080 = true) {h m k a b : ℝ}
    (h0 : 0 ≤ h) (h1 : h < 1) (Hm : m * EHForm.q0 h = h * EHForm.ww h) (Hk : k * EHForm.q0 h = EHForm.kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b := by
  obtain ⟨ha, hb0, hb1, hbar⟩ := hp
  have he : 0 < 1 - h := by linarith
  have hq := q0_pos h0 h1.le
  obtain ⟨t, ht⟩ : ∃ t, t = (b - h) / (1 - h) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (a - 1) / (1 - h) := ⟨_, rfl⟩
  have eb : b = h + (1 - h) * t := by rw [ht]; field_simp; ring
  have ea : a = 1 + (1 - h) * A := by rw [hA]; field_simp; ring
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) he.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one he]; linarith
  have A0 : 0 ≤ A := by rw [hA]; exact div_nonneg (by linarith) he.le
  have hA4 : 4 * A ≤ t ^ 2 * (5 - t ^ 2) := by
    rw [ea, eb] at hbar
    have : (1 - h) ^ 4 * (4 * A) ≤ (1 - h) ^ 4 * (t ^ 2 * (5 - t ^ 2)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have t0' : 0 < t := by
    rcases t0.eq_or_lt with h' | h'
    · exfalso
      rw [← h'] at hA4 eb
      have hA0 : A = 0 := by linarith
      obtain ⟨n, hz, -⟩ := nu1_link (t := 0) (S := 0) (aa := a) (bb := b) Hm Hk (by rw [ea, hA0]; ring) (by rw [eb])
      have : 0 < 16 * EHForm.q0 h * nF m k a b := by positivity
      rw [hz] at this; simp at this
    · exact h'
  have ht2 := pow_pos t0' 2
  have eS : A = A / t ^ 2 * t ^ 2 := by field_simp
  have S0 : 0 ≤ A / t ^ 2 := by positivity
  have S4 : 4 * (A / t ^ 2) ≤ 5 - t ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht2]; linarith
  have ea' : a = 1 + (1 - h) * (A / t ^ 2) * t ^ 2 := by rw [mul_assoc, ← eS]; exact ea
  rcases box1 hT1 h0 h1.le t0' t1 S0 (by linarith) with h' | ⟨c1, c2, c3⟩ | h' | h'
  · linarith
  · rw [← sq, ← eS] at c3
    have h5 : t ^ 2 ≤ 1 := by nlinarith
    have hA1 : A ≤ 1 := by nlinarith
    refine crit_chart2 hT2 c1 h1 Hm Hk ?_ ?_ ?_ hb1 hN
    · rw [ea]; nlinarith
    · rw [ea]; nlinarith
    · rw [eb]; nlinarith
  · obtain ⟨n, hn1, hn2⟩ := nu1_link Hm Hk ea' eb
    have h2 : (1 - h) ^ 3 * (t ^ 2 * n) < 0 := mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg ht2 (hn2 h'))
    have h1 : 0 < 16 * EHForm.q0 h * nF m k a b := by positivity
    rw [← hn1] at h2; linarith
  · obtain ⟨l1, k1, l2, k2, p1, p2, p3, p4, p5, p6, H⟩ := h'
    exact ch1_crit h0 h1 t0' t1 S0 p1 p2 p3 p4 p5 p6 Hm Hk ea' eb hN H

end

end BirkhoffGlobalSection.EHCheck

open BirkhoffGlobalSection

open EHForm EHCheck

private theorem solution
    (h₁ : ∃ T : T, chk1 T 8388608 8388608 8388608 8388608 10485760 10485760 = true)
    (h₂ : ∃ T : T, chk2 T 3358720 3358720 8388608 8388608 83886080 83886080 = true)
    (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b :=
  by obtain ⟨T1, e1⟩ := h₁; obtain ⟨T2, e2⟩ := h₂; exact BirkhoffGlobalSection.EHCheck.crit_all e1 e2 h0 h1 hm hk hp hN

end

namespace BirkhoffGlobalSection

open EHForm EHCheck

/-- Two accepted subdivision trees, one for each chart, imply the inequalities `CritForm` at all positions of the critical
level, for all values `0 ≤ h < 1` of the parameter. -/
theorem eh_critical_form_of_subdivision
    (h₁ : ∃ T : T, chk1 T 8388608 8388608 8388608 8388608 10485760 10485760 = true)
    (h₂ : ∃ T : T, chk2 T 3358720 3358720 8388608 8388608 83886080 83886080 = true)
    (h m k a b : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) (hm : m * q0 h = h * ww h) (hk : k * q0 h = kq h)
    (hp : Pos h a b) (hN : 0 < nF m k a b) : CritForm m k a b := by
  first
  | exact _root_.solution h₁ h₂ h m k a b h0 h1 hm hk hp hN
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
