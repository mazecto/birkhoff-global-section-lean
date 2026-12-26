import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree

section




/-!
# Convexity of the Levi-Civita component is monotone in `c`

Write `K = |w - A(z)|²/2 + V_c(z)` with `V_c = V₀ + c|z|²`. With `u = w - A`, the second derivative
along a tangent vector `(ξ, η)` is `|ζ|² - u·A''[ξ,ξ] + V_c''[ξ,ξ]`, `ζ = η - DA ξ`, and tangency is
`u·ζ + V_c'ξ = 0`.
-/

namespace BirkhoffGlobalSection.HessMono

open BirkhoffGlobalSection BirkhoffGlobalSection.TangentialHessian

noncomputable section

private def A1 (μ x y : ℝ) : ℝ := (2 * x ^ 2 + 2 * y ^ 2 + μ) * y
private def A2 (μ x y : ℝ) : ℝ := (μ - 2 * x ^ 2 - 2 * y ^ 2) * x
private def L1 (μ x y a b : ℝ) : ℝ := 4 * x * y * a + (2 * x ^ 2 + 6 * y ^ 2 + μ) * b
private def L2 (μ x y a b : ℝ) : ℝ := (μ - 6 * x ^ 2 - 2 * y ^ 2) * a - 4 * x * y * b
private def B1 (x y a b : ℝ) : ℝ := 4 * y * a ^ 2 + 8 * x * a * b + 12 * y * b ^ 2
private def B2 (x y a b : ℝ) : ℝ := -12 * x * a ^ 2 - 8 * y * a * b - 4 * x * b ^ 2

private def VG (μ c r x y a b : ℝ) : ℝ :=
  kGradR μ c r ![x, y, A1 μ x y, A2 μ x y] 0 * a + kGradR μ c r ![x, y, A1 μ x y, A2 μ x y] 1 * b

private def VH (μ c r x y a b : ℝ) : ℝ :=
  ∑ k, ∑ l, (![a, b, L1 μ x y a b, L2 μ x y a b] : Phase) k *
    (![a, b, L1 μ x y a b, L2 μ x y a b] : Phase) l * kHessR μ c r ![x, y, A1 μ x y, A2 μ x y] k l

private theorem grad_split (μ c r : ℝ) (s v : Phase) :
    ∑ i, kGradR μ c r s i * v i =
      (s 2 - A1 μ (s 0) (s 1)) * (v 2 - L1 μ (s 0) (s 1) (v 0) (v 1))
      + (s 3 - A2 μ (s 0) (s 1)) * (v 3 - L2 μ (s 0) (s 1) (v 0) (v 1))
      + VG μ c r (s 0) (s 1) (v 0) (v 1) := by
  simp [Fin.sum_univ_four, VG, kGradR, dP, dZ, dD, zNormSq, A1, A2, L1, L2]
  ring

private theorem hess_split (μ c r : ℝ) (s v : Phase) :
    ∑ k, ∑ l, v k * v l * kHessR μ c r s k l =
      (v 2 - L1 μ (s 0) (s 1) (v 0) (v 1)) ^ 2 + (v 3 - L2 μ (s 0) (s 1) (v 0) (v 1)) ^ 2
      - ((s 2 - A1 μ (s 0) (s 1)) * B1 (s 0) (s 1) (v 0) (v 1)
        + (s 3 - A2 μ (s 0) (s 1)) * B2 (s 0) (s 1) (v 0) (v 1))
      + VH μ c r (s 0) (s 1) (v 0) (v 1) := by
  simp [Fin.sum_univ_four, VH, kHessR, hP, hZ, hD, dZ, dD, zNormSq, A1, A2, L1, L2, B1, B2]
  ring

private theorem VG_c (μ c c₀ r x y a b : ℝ) :
    VG μ c r x y a b = VG μ c₀ r x y a b + 2 * (c - c₀) * (x * a + y * b) := by
  simp [VG, kGradR, dP]; ring

private theorem VH_c (μ c c₀ r x y a b : ℝ) :
    VH μ c r x y a b = VH μ c₀ r x y a b + 2 * (c - c₀) * (a ^ 2 + b ^ 2) := by
  simp [Fin.sum_univ_four, VH, kHessR, hP]; ring

private theorem fderiv_eq_sum (F : Phase → ℝ) (s v : Phase) :
    fderiv ℝ F s v = ∑ i, partialDerivative F s i * v i := by
  have hv : v = ∑ i, v i • coordinateVector i := by
    ext j; simp [coordinateVector, Finset.sum_apply]
  conv_lhs => rw [hv]
  simp [partialDerivative, mul_comm]

/-- The point with the same position over the lower level, in the direction `e^{iθ}`. -/
private def lift (μ d : ℝ) (q : Phase × ℝ) : Phase :=
  let ρ := Real.sqrt ((q.1 2 - A1 μ (q.1 0) (q.1 1)) ^ 2 + (q.1 3 - A2 μ (q.1 0) (q.1 1)) ^ 2
    + 2 * d * (q.1 0 ^ 2 + q.1 1 ^ 2))
  ![q.1 0, q.1 1, A1 μ (q.1 0) (q.1 1) + ρ * Real.cos q.2, A2 μ (q.1 0) (q.1 1) + ρ * Real.sin q.2]

private theorem lift_continuous (μ d : ℝ) : Continuous (lift μ d) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [lift, A1, A2] <;> fun_prop

private theorem K_split (μ c c₀ : ℝ) (s : Phase) :
    leviCivitaHamiltonian μ c s = ((s 2 - A1 μ (s 0) (s 1)) ^ 2 + (s 3 - A2 μ (s 0) (s 1)) ^ 2) / 2
      + (c - c₀) * (s 0 ^ 2 + s 1 ^ 2)
      + leviCivitaHamiltonian μ c₀ ![s 0, s 1, A1 μ (s 0) (s 1), A2 μ (s 0) (s 1)] := by
  simp [leviCivitaHamiltonian, zNormSq, wNormSq, secondCollisionDistanceSq, A1, A2]
  ring

private theorem lift_mem {μ c c₀ : ℝ} (hμ1 : μ < 1) (hc : c₀ ≤ c) {s : Phase}
    (hs : s ∈ leftEnergyComponent μ c) (θ : ℝ) :
    lift μ (c - c₀) (s, θ) ∈ leftEnergyComponent μ c₀ := by
  have hne : (leftEnergyComponent μ c).Nonempty := ⟨s, hs⟩
  have hbase : leftCollisionPoint μ ∈ leftEnergyComponent μ c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hpre : IsPreconnected (lift μ (c - c₀) '' (leftEnergyComponent μ c ×ˢ Set.univ)) :=
    (isPreconnected_connectedComponentIn.prod isPreconnected_univ).image _
      (lift_continuous _ _).continuousOn
  have hsub : lift μ (c - c₀) '' (leftEnergyComponent μ c ×ˢ Set.univ) ⊆ regularEnergyLocus μ c₀ := by
    rintro _ ⟨⟨t, φ⟩, ⟨ht, -⟩, rfl⟩
    obtain ⟨hK, hD⟩ := connectedComponentIn_subset _ _ ht
    have hd : 0 ≤ c - c₀ := by linarith
    refine ⟨?_, by simpa [lift, secondCollisionDistanceSq] using hD⟩
    rw [K_split μ c c₀] at hK
    rw [K_split μ c₀ c₀]
    simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (t 2 - A1 μ (t 0) (t 1)) ^ 2
      + (t 3 - A2 μ (t 0) (t 1)) ^ 2 + 2 * (c - c₀) * (t 0 ^ 2 + t 1 ^ 2))
    have hcs := Real.sin_sq_add_cos_sq φ
    set ρ := Real.sqrt ((t 2 - A1 μ (t 0) (t 1)) ^ 2
      + (t 3 - A2 μ (t 0) (t 1)) ^ 2 + 2 * (c - c₀) * (t 0 ^ 2 + t 1 ^ 2))
    have : ρ ^ 2 * Real.cos φ ^ 2 + ρ ^ 2 * Real.sin φ ^ 2 = ρ ^ 2 := by
      rw [← mul_add, add_comm, hcs, mul_one]
    linear_combination hK + (1 / 2) * this + (1 / 2) * hsq
  have hb : leftCollisionPoint μ ∈ lift μ (c - c₀) '' (leftEnergyComponent μ c ×ˢ Set.univ) := by
    refine ⟨(leftCollisionPoint μ, 0), ⟨hbase, trivial⟩, ?_⟩
    have h1 : (0 : ℝ) ≤ 1 - μ := by linarith
    ext i; fin_cases i <;> simp [lift, leftCollisionPoint, A1, A2, Real.sqrt_sq (Real.sqrt_nonneg _)]
  exact hpre.subset_connectedComponentIn hb hsub ⟨(s, θ), ⟨hs, trivial⟩, rfl⟩

/-- The radius over the lower level is positive. -/
private theorem radius_pos {d x y u1 u2 : ℝ} (hd0 : 0 < d) (h : ¬ (x = 0 ∧ y = 0 ∧ u1 = 0 ∧ u2 = 0)) :
    0 < u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2) := by
  by_contra hn
  have hn := not_lt.mp hn
  have h1 := mul_nonneg hd0.le (sq_nonneg x)
  have h2 := mul_nonneg hd0.le (sq_nonneg y)
  have h3 := sq_nonneg u1
  have h4 := sq_nonneg u2
  have k1 : d * x ^ 2 = 0 := by linarith
  have k2 : d * y ^ 2 = 0 := by linarith
  have k3 : u1 ^ 2 = 0 := by linarith
  have k4 : u2 ^ 2 = 0 := by linarith
  refine h ⟨?_, ?_, by simpa using k3, by simpa using k4⟩
  · simpa [hd0.ne'] using k1
  · simpa [hd0.ne'] using k2

/-- Pure algebra: positivity in every direction at the lower level gives positivity at the upper one. -/
private theorem mono_core {d x y u1 u2 a b ζ1 ζ2 G H E1 E2 N : ℝ} (hd0 : 0 < d)
    (hNdef : N = u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2)) (hN : 0 < N)
    (low : ∀ θ : ℝ, 0 < G ^ 2 / N
      - Real.sqrt N * (Real.cos θ * E1 + Real.sin θ * E2) + H)
    (ht2 : u1 * ζ1 + u2 * ζ2 + (G + 2 * d * (x * a + y * b)) = 0) :
    0 < ζ1 ^ 2 + ζ2 ^ 2 - (u1 * E1 + u2 * E2) + (H + 2 * d * (a ^ 2 + b ^ 2)) := by
  set ρ := Real.sqrt N with hρ
  -- choose the direction of `u`
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, u1 = Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.cos θ ∧
      u2 = Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sin θ := by
    have hn : ‖(⟨u1, u2⟩ : ℂ)‖ = Real.sqrt (u1 ^ 2 + u2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
    refine ⟨Complex.arg ⟨u1, u2⟩, ?_, ?_⟩
    · rw [← hn, Complex.norm_mul_cos_arg]
    · rw [← hn, Complex.norm_mul_sin_arg]
  set σ := Real.sqrt (u1 ^ 2 + u2 ^ 2) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσρ : σ ≤ ρ := Real.sqrt_le_sqrt (by rw [hNdef]; nlinarith [mul_nonneg hd0.le (sq_nonneg x), mul_nonneg hd0.le (sq_nonneg y)])
  have l1 := low θ
  have l2 := low (θ + Real.pi)
  rw [Real.cos_add_pi, Real.sin_add_pi] at l2
  set E := Real.cos θ * E1 + Real.sin θ * E2 with hE
  have hu : u1 * E1 + u2 * E2 = σ * E := by
    rw [hE]; linear_combination E1 * hθ1 + E2 * hθ2
  have l2' : 0 < G ^ 2 / N + ρ * E + H := by rw [hE]; linarith
  have hbound : σ * E < G ^ 2 / N + H := by
    rcases le_total 0 E with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_right hσρ h0]
    · nlinarith [mul_nonneg hσ0 (neg_nonneg.mpr h0)
        , mul_le_mul_of_nonneg_right hσρ (neg_nonneg.mpr h0)]
  -- Cauchy--Schwarz
  have hG' : G = -(u1 * ζ1 + u2 * ζ2 + 2 * d * (x * a + y * b)) := by linarith
  have hCS : G ^ 2 ≤ N * (ζ1 ^ 2 + ζ2 ^ 2 + 2 * d * (a ^ 2 + b ^ 2)) := by
    rw [hG', hNdef]
    nlinarith [sq_nonneg (u1 * ζ2 - u2 * ζ1), mul_nonneg hd0.le (sq_nonneg (u1 * a - x * ζ1)),
      mul_nonneg hd0.le (sq_nonneg (u1 * b - y * ζ1)), mul_nonneg hd0.le (sq_nonneg (u2 * a - x * ζ2)),
      mul_nonneg hd0.le (sq_nonneg (u2 * b - y * ζ2)), mul_nonneg (mul_nonneg hd0.le hd0.le)
        (sq_nonneg (x * b - y * a))]
  have hdiv : G ^ 2 / N ≤ ζ1 ^ 2 + ζ2 ^ 2 + 2 * d * (a ^ 2 + b ^ 2) := by
    rw [div_le_iff₀ hN]; linarith
  rw [hu]
  linarith

set_option maxHeartbeats 1600000 in
private theorem mono_aux (μ c₀ c : ℝ) (hμ1 : μ < 1) (hc : c₀ ≤ c)
    (h : HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c₀) (leftEnergyComponent μ c₀)) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  have hU : ∀ c', ∀ s ∈ leftEnergyComponent μ c', s ∈ U := fun c' s hs =>
    (connectedComponentIn_subset _ _ hs).2
  refine ⟨fun s hs => (leviCivita_smoothAt_of_secondCollisionFree μ c s (hU c s hs)).of_le
      (WithTop.coe_le_coe.mpr le_top), fun s hs v hv ht => ?_⟩
  rcases hc.eq_or_lt with rfl | hlt
  · exact h.2 s hs v hv ht
  -- pointwise information at the lower level
  have key : ∀ θ : ℝ, ∀ v' : Phase, v' ≠ 0 →
      ∑ i, kGradR μ c₀ (rD s) (lift μ (c - c₀) (s, θ)) i * v' i = 0 →
      0 < ∑ k, ∑ l, v' k * v' l * kHessR μ c₀ (rD s) (lift μ (c - c₀) (s, θ)) k l := by
    intro θ v' hv' ht'
    have hm := lift_mem hμ1 hc hs θ
    have hr : rD (lift μ (c - c₀) (s, θ)) = rD s := by
      simp [rD, secondCollisionDistanceSq, lift]
    have h1 := h.2 _ hm v' hv' (by
      rw [fderiv_eq_sum, ← ht']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(leviCivita_explicit_derivatives μ c₀).1 _ (hU _ _ hm) i, kGrad, hr])
    rw [(leviCivita_explicit_derivatives μ c₀).2.1 _ (hU _ _ hm) v' v'] at h1
    simpa only [kHess, hr] using h1
  rw [(leviCivita_explicit_derivatives μ c).2.1 s (hU c s hs) v v]
  rw [fderiv_eq_sum] at ht
  have ht2 : ∑ i, kGradR μ c (rD s) s i * v i = 0 := by
    rw [← ht]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(leviCivita_explicit_derivatives μ c).1 _ (hU _ _ hs) i, kGrad]
  have hK := (connectedComponentIn_subset _ _ hs).1
  show 0 < ∑ k, ∑ l, v k * v l * kHessR μ c (rD s) s k l
  rw [grad_split, VG_c μ c c₀] at ht2
  rw [hess_split, VH_c μ c c₀]
  have key' := key
  simp only [grad_split, hess_split] at key'
  simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key'
  generalize hr : rD s = r at *
  set x := s 0 with hx
  set y := s 1 with hy
  set u1 := s 2 - A1 μ x y with hu1
  set u2 := s 3 - A2 μ x y with hu2
  set a := v 0 with ha
  set b := v 1 with hb
  set d := c - c₀ with hd
  have hd0 : 0 < d := by linarith
  -- the radius over the lower level is positive
  have hN : 0 < u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2) := by
    refine radius_pos hd0 ?_
    rintro ⟨hx0, hy0, hu10, hu20⟩
    rw [K_split μ c c₀, ← hx, ← hy, ← hu1, ← hu2, hx0, hy0, hu10, hu20] at hK
    simp [leviCivitaHamiltonian, zNormSq, wNormSq, A1, A2] at hK
    linarith
  set N := u1 ^ 2 + u2 ^ 2 + 2 * d * (x ^ 2 + y ^ 2) with hNdef
  set ρ := Real.sqrt N with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hN
  have hρ2 : ρ ^ 2 = N := Real.sq_sqrt hN.le
  set ζ1 := v 2 - L1 μ x y a b
  set ζ2 := v 3 - L2 μ x y a b
  set G := VG μ c₀ r x y a b with hG
  set H := VH μ c₀ r x y a b with hH
  by_cases hab : a = 0 ∧ b = 0
  · -- vertical vectors
    obtain ⟨ha0, hb0⟩ := hab
    have hH0 : H = 0 := by rw [hH, ha0, hb0]; simp [VH, Fin.sum_univ_four, L1, L2]
    have hz1 : ζ1 = v 2 := by simp [ζ1, ha0, hb0, L1]
    have hz2 : ζ2 = v 3 := by simp [ζ2, ha0, hb0, L2]
    have hB1 : B1 x y a b = 0 := by simp [B1, ha0, hb0]
    have hB2 : B2 x y a b = 0 := by simp [B2, ha0, hb0]
    rw [hH0, hB1, hB2, hz1, hz2, ha0, hb0]
    have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hv (funext fun i => by fin_cases i <;> simp [hh.1, hh.2, ← ha, ← hb, ha0, hb0])
    rcases this with h2 | h3
    · have := pow_pos (abs_pos.mpr h2) 2; rw [sq_abs] at this
      nlinarith [sq_nonneg (v 3)]
    · have := pow_pos (abs_pos.mpr h3) 2; rw [sq_abs] at this
      nlinarith [sq_nonneg (v 2)]
  -- the two test directions give a bound for every unit direction
  have low : ∀ θ : ℝ, 0 < G ^ 2 / N
      - ρ * (Real.cos θ * B1 x y a b + Real.sin θ * B2 x y a b) + H := by
    intro θ
    have hcs := Real.sin_sq_add_cos_sq θ
    have h1 := key' θ ![a, b, L1 μ x y a b - G / N * (ρ * Real.cos θ),
      L2 μ x y a b - G / N * (ρ * Real.sin θ)] (by
        intro h0
        exact hab ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hG, ← hH] at h1
    have e1 : ρ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = N := by rw [hcs, mul_one, hρ2]
    have h2 := h1 (by
      have : G / N * N = G := div_mul_cancel₀ _ hN.ne'
      linear_combination (-(G / N)) * e1 - this)
    have e2 : G ^ 2 / N = (G / N) ^ 2 * N := by field_simp
    rw [e2]
    nlinarith [h2, e1]
  exact mono_core hd0 hNdef hN low ht2

end

end BirkhoffGlobalSection.HessMono

/-!
# The potential part of the Hessian of the Levi-Civita Hamiltonian
-/

namespace BirkhoffGlobalSection.HessPot

open BirkhoffGlobalSection BirkhoffGlobalSection.TangentialHessian BirkhoffGlobalSection.HessMono

noncomputable section

private def WW (x y a b : ℝ) : ℝ :=
  (a ^ 2 - b ^ 2) * ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 - (4 * x * y) ^ 2)
    - 2 * a * b * (2 * (1 - 2 * (x ^ 2 - y ^ 2)) * (4 * x * y))

private theorem VH_eq {x y a b r : ℝ} (hr : 0 < r)
    (hD : r ^ 2 = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2) (μ c : ℝ) :
    VH μ c r x y a b = (2 * c - μ ^ 2) * (a ^ 2 + b ^ 2)
      - (12 * (x ^ 2 + y ^ 2) ^ 2 * (a ^ 2 + b ^ 2) + 48 * (x ^ 2 + y ^ 2) * (x * a + y * b) ^ 2)
      + 12 * μ * ((x ^ 2 + y ^ 2) * (a ^ 2 - b ^ 2) + (x ^ 2 - y ^ 2) * (a ^ 2 + b ^ 2))
      - μ * (2 * (a ^ 2 + b ^ 2) / r ^ 3 + 12 * (x ^ 2 + y ^ 2) * WW x y a b / r ^ 5) := by
  have h3 : r⁻¹ ^ 3 = ((2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2) * r⁻¹ ^ 5 := by
    rw [← hD]; field_simp
  have h1 : r⁻¹ = ((2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2) ^ 2 * r⁻¹ ^ 5 := by
    rw [← hD]; field_simp
  simp only [VH, kHessR, WW, div_eq_mul_inv, mul_inv, ← inv_pow]
  simp only [Fin.sum_univ_four, hP, hZ, TangentialHessian.hD, dZ, dD, zNormSq, A1, A2, L1, L2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  rw [h3]
  generalize hj : r⁻¹ ^ 5 = j at *
  rw [h1]
  ring

private theorem WW_le (x y a b : ℝ) {r : ℝ}
    (hD : r ^ 2 = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2) :
    WW x y a b ≤ (a ^ 2 + b ^ 2) * r ^ 2 := by
  have : (a ^ 2 + b ^ 2) * r ^ 2 - WW x y a b =
      2 * (b * (1 - 2 * (x ^ 2 - y ^ 2)) + a * (4 * x * y)) ^ 2 := by
    rw [hD, WW]; ring
  nlinarith [sq_nonneg (b * (1 - 2 * (x ^ 2 - y ^ 2)) + a * (4 * x * y))]

/-- Lower bound for the potential part. -/
private theorem VH_ge {μ c x y a b r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hD : r ^ 2 = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2) :
    (2 * c - μ ^ 2 - 60 * (x ^ 2 + y ^ 2) ^ 2
      - 2 * μ * (6 * (2 * y ^ 2) + (1 + 6 * (x ^ 2 + y ^ 2)) / r ^ 3)) * (a ^ 2 + b ^ 2)
      ≤ VH μ c r x y a b := by
  rw [VH_eq hr hD]
  have h1 : 12 * (x ^ 2 + y ^ 2) * WW x y a b / r ^ 5 ≤
      12 * (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) / r ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (WW_le x y a b hD)
      (by positivity : 0 ≤ 12 * (x ^ 2 + y ^ 2) * r ^ 3)
    nlinarith
  have h2 : (x * a + y * b) ^ 2 ≤ (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (x * b - y * a)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 48 * (x ^ 2 + y ^ 2))
  have h4 := mul_le_mul_of_nonneg_left h1 hμ
  have h5 : 0 ≤ μ * ((x ^ 2 + y ^ 2) * a ^ 2) := by positivity
  have e : (1 + 6 * (x ^ 2 + y ^ 2)) / r ^ 3 * (a ^ 2 + b ^ 2) =
      (2 * (a ^ 2 + b ^ 2) / r ^ 3 + 12 * (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) / r ^ 3) / 2 := by ring
  have e2 : 2 * μ * (6 * (2 * y ^ 2) + (1 + 6 * (x ^ 2 + y ^ 2)) / r ^ 3) * (a ^ 2 + b ^ 2) =
      24 * μ * y ^ 2 * (a ^ 2 + b ^ 2)
      + μ * (2 * (a ^ 2 + b ^ 2) / r ^ 3 + 12 * (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) / r ^ 3) := by
    linear_combination 2 * μ * e
  rw [sub_mul, e2]
  nlinarith

/-- The second derivative of the magnetic part. -/
private theorem B_sq (x y a b : ℝ) :
    B1 x y a b ^ 2 + B2 x y a b ^ 2 ≤ 144 * (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by
  have : 144 * (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) ^ 2 - (B1 x y a b ^ 2 + B2 x y a b ^ 2) =
      128 * (a ^ 2 + b ^ 2) * (x * b - y * a) ^ 2 := by
    unfold B1 B2; ring
  nlinarith [mul_nonneg (by positivity : 0 ≤ a ^ 2 + b ^ 2) (sq_nonneg (x * b - y * a))]

end

end BirkhoffGlobalSection.HessPot

/-!
# A sufficient condition for convexity in the position variables

`ζ = X + iY` is the position relative to the primary, `r = |ζ|`, `u = 1/|1 - ζ|`, `C = 2c + μ(1-μ)`.
-/

namespace BirkhoffGlobalSection.PosCrit

open BirkhoffGlobalSection BirkhoffGlobalSection.TangentialHessian BirkhoffGlobalSection.HessMono
  BirkhoffGlobalSection.HessPot

noncomputable section

private def fN (μ C r X u : ℝ) : ℝ :=
  (1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - C * r / 2
private def fP (μ C r X u : ℝ) : ℝ :=
  3 / 2 * (1 - μ) * r ^ 2 + μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u + 2 * (r ^ 2 - X) * (1 - u ^ 3)) - C / 2
private def fA (μ C r X u : ℝ) : ℝ :=
  C / 2 - 15 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
    + (1 - u ^ 3) * (14 * r ^ 2 - 10 * X) + 12 * (r ^ 2 - X) ^ 2 * u ^ 5)
private def fD (μ C r X Y u : ℝ) : ℝ :=
  C / 2 - 3 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
    + (1 - u ^ 3) * (2 * r ^ 2 + 2 * X) + 12 * Y ^ 2 * u ^ 5)
private def fB (μ r X u : ℝ) : ℝ := -μ * (3 * (1 - u ^ 3) + 6 * (r ^ 2 - X) * u ^ 5)

private theorem VH_polar (μ c x y a b u : ℝ) (hu : 0 < u)
    (hu2 : u ^ 2 * ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 + (4 * x * y) ^ 2) = 1) :
    VH μ c u⁻¹ x y (x * a - y * b) (x * b + y * a) =
      2 * (x ^ 2 + y ^ 2) * (fA μ (2 * c + μ * (1 - μ)) (2 * (x ^ 2 + y ^ 2)) (2 * (x ^ 2 - y ^ 2)) u * a ^ 2
        + 2 * (fB μ (2 * (x ^ 2 + y ^ 2)) (2 * (x ^ 2 - y ^ 2)) u * (4 * x * y)) * a * b
        + fD μ (2 * c + μ * (1 - μ)) (2 * (x ^ 2 + y ^ 2)) (2 * (x ^ 2 - y ^ 2)) (4 * x * y) u * b ^ 2) := by
  have hD : u⁻¹ ^ 2 = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2 := by
    rw [inv_pow, inv_eq_one_div, div_eq_iff (by positivity)]; linarith
  rw [VH_eq (inv_pos.mpr hu) hD]
  simp only [div_eq_mul_inv, ← inv_pow, inv_inv]
  have h3 : u ^ 3 = ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 + (4 * x * y) ^ 2) * u ^ 5 := by
    linear_combination (-u ^ 3) * hu2
  have h1 : u = ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 + (4 * x * y) ^ 2) ^ 2 * u ^ 5 := by
    linear_combination (-u - u ^ 3 * ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 + (4 * x * y) ^ 2)) * hu2
  unfold fA fB fD WW
  rw [h3]
  generalize u ^ 5 = j at *
  rw [h1]
  ring

private theorem VG_polar (μ c x y a b u : ℝ) (hu : 0 < u)
    (hu2 : u ^ 2 * ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 + (4 * x * y) ^ 2) = 1) :
    VG μ c u⁻¹ x y (x * a - y * b) (x * b + y * a) =
      -(2 * (x ^ 2 + y ^ 2)) * (a * fP μ (2 * c + μ * (1 - μ)) (2 * (x ^ 2 + y ^ 2)) (2 * (x ^ 2 - y ^ 2)) u
        + b * (μ * (1 - u ^ 3) * (4 * x * y))) := by
  have h1 : u = ((1 - 2 * (x ^ 2 - y ^ 2)) ^ 2 + (4 * x * y) ^ 2) * u ^ 3 := by
    linear_combination (-u) * hu2
  simp only [VG, kGradR, dP, dZ, dD, zNormSq, A1, A2, fP, div_eq_mul_inv, mul_inv, ← inv_pow, inv_inv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize u ^ 3 = j at *
  rw [h1]
  ring

private theorem B_polar (x y a b : ℝ) :
    B1 x y (x * a - y * b) (x * b + y * a) ^ 2 + B2 x y (x * a - y * b) (x * b + y * a) ^ 2 =
      16 * (x ^ 2 + y ^ 2) ^ 3 * (9 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4) := by
  unfold B1 B2; ring

private theorem K_polar (μ c : ℝ) (s : Phase) :
    leviCivitaHamiltonian μ c s = ((s 2 - A1 μ (s 0) (s 1)) ^ 2 + (s 3 - A2 μ (s 0) (s 1)) ^ 2) / 2
      - fN μ (2 * c + μ * (1 - μ)) (2 * (s 0 ^ 2 + s 1 ^ 2)) (2 * (s 0 ^ 2 - s 1 ^ 2)) (rD s)⁻¹ / 2 := by
  unfold leviCivitaHamiltonian rD zNormSq wNormSq A1 A2 fN; ring

/-- Algebraic core for a nonzero horizontal part. -/
private theorem core {r t k k' M N U1 U2 ζ1 ζ2 E1 E2 g q H Q4 : ℝ} (hr : 0 < r) (hk : 0 < k) (hk' : 0 < k')
    (hkk : 1 ≤ k * k') (hM : 0 ≤ M) (hQ : Q4 ≤ M ^ 2) (hN : N = U1 ^ 2 + U2 ^ 2)
    (hE : E1 ^ 2 + E2 ^ 2 = 2 * r ^ 3 * Q4) (ht : U1 * ζ1 + U2 * ζ2 + -r * g = 0) (hH : H = r * q)
    (hpos : 0 < q + r * (2 * t * g - t ^ 2 * N) - M * (k * r / 2 + k' * N)) :
    0 < ζ1 ^ 2 + ζ2 ^ 2 - (U1 * E1 + U2 * E2) + H := by
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have h1 : r ^ 2 * (2 * t * g - t ^ 2 * N) ≤ ζ1 ^ 2 + ζ2 ^ 2 := by
    have e : ζ1 ^ 2 + ζ2 ^ 2 - r ^ 2 * (2 * t * g - t ^ 2 * N) =
        (ζ1 - r * t * U1) ^ 2 + (ζ2 - r * t * U2) ^ 2 := by
      rw [hN]; linear_combination (2 * r * t) * ht
    nlinarith [sq_nonneg (ζ1 - r * t * U1), sq_nonneg (ζ2 - r * t * U2)]
  have h2 : U1 * E1 + U2 * E2 ≤ r * (M * (k * r / 2 + k' * N)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have a1 : (U1 * E1 + U2 * E2) ^ 2 ≤ N * (E1 ^ 2 + E2 ^ 2) := by
      rw [hN]; nlinarith [sq_nonneg (U1 * E2 - U2 * E1)]
    have a2 : N * (E1 ^ 2 + E2 ^ 2) ≤ N * (2 * r ^ 3 * M ^ 2) := by
      rw [hE]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity)) hN0
    have a3 : 2 * (r * N) ≤ (k * r / 2 + k' * N) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hkk (by positivity : 0 ≤ 2 * (r * N))
      nlinarith [sq_nonneg (k * r / 2 - k' * N)]
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ r ^ 2 * M ^ 2)
    calc _ ≤ _ := a1
      _ ≤ _ := a2
      _ = r ^ 2 * M ^ 2 * (2 * (r * N)) := by ring
      _ ≤ _ := a4
      _ = _ := by ring
  have h3 := mul_pos hr hpos
  rw [hH]
  nlinarith

private theorem vert {v : Phase} (hv : v ≠ 0) (h0 : v 0 = 0) (h1 : v 1 = 0) : 0 < v 2 ^ 2 + v 3 ^ 2 := by
  by_contra hh
  have h3 : v 2 ^ 2 = 0 := by linarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have h4 : v 3 ^ 2 = 0 := by linarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
  have h4 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
  exact hv (funext fun i => by fin_cases i <;> simp [h3, h4, h0, h1])

private def Cond (μ C R : ℝ) : Prop := ∀ r X Y u : ℝ, 0 < r → r < R → X ^ 2 + Y ^ 2 = r ^ 2 → 0 < u →
  u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 → 0 ≤ fN μ C r X u → ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
  ∃ t k k' M : ℝ, 0 < k ∧ 0 < k' ∧ 1 ≤ k * k' ∧ 0 ≤ M ∧ 9 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 ≤ M ^ 2 ∧
    0 < fA μ C r X u * a ^ 2 + 2 * (fB μ r X u * Y) * a * b + fD μ C r X Y u * b ^ 2
      + r * (2 * t * (a * fP μ C r X u + b * (μ * (1 - u ^ 3) * Y)) - t ^ 2 * fN μ C r X u)
      - M * (k * r / 2 + k' * fN μ C r X u)

private def Barr (μ C R : ℝ) : Prop := ∀ X Y u : ℝ, X ^ 2 + Y ^ 2 = R ^ 2 → 0 < u →
  u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 → fN μ C R X u < 0

private theorem u_rel {s : Phase} (hU : 0 < secondCollisionDistanceSq s) : 0 < (rD s)⁻¹ ∧
    (rD s)⁻¹ ^ 2 * ((1 - 2 * (s 0 ^ 2 - s 1 ^ 2)) ^ 2 + (4 * s 0 * s 1) ^ 2) = 1 := by
  have hm : 0 < rD s := Real.sqrt_pos.mpr hU
  refine ⟨inv_pos.mpr hm, ?_⟩
  have : (1 - 2 * (s 0 ^ 2 - s 1 ^ 2)) ^ 2 + (4 * s 0 * s 1) ^ 2 = rD s ^ 2 := by
    rw [rD, Real.sq_sqrt hU.le]; unfold secondCollisionDistanceSq; ring
  rw [this, inv_pow, inv_mul_cancel₀ (by positivity)]

private theorem confine {μ c R : ℝ} (hR : 0 < R) (hb : Barr μ (2 * c + μ * (1 - μ)) R) :
    ∀ s ∈ leftEnergyComponent μ c, 2 * (s 0 ^ 2 + s 1 ^ 2) < R := by
  intro s hs
  by_contra hlt
  push Not at hlt
  have hne : (leftEnergyComponent μ c).Nonempty := ⟨s, hs⟩
  have hbase : leftCollisionPoint μ ∈ leftEnergyComponent μ c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hpre : IsPreconnected (leftEnergyComponent μ c) := isPreconnected_connectedComponentIn
  have hcont : Continuous fun s : Phase => 2 * (s 0 ^ 2 + s 1 ^ 2) := by fun_prop
  have hiv := hpre.intermediate_value hbase hs hcont.continuousOn
  have hz0 : 2 * (leftCollisionPoint μ 0 ^ 2 + leftCollisionPoint μ 1 ^ 2) = 0 := by
    simp [leftCollisionPoint]
  simp only [hz0] at hiv
  obtain ⟨s', hs', hz'⟩ := hiv ⟨hR.le, hlt⟩
  obtain ⟨hK, hU⟩ := connectedComponentIn_subset _ _ hs'
  obtain ⟨hu, hu2⟩ := u_rel hU
  simp only at hz'
  have := hb (2 * (s' 0 ^ 2 - s' 1 ^ 2)) (4 * s' 0 * s' 1) _ (by rw [← hz']; ring) hu hu2
  rw [K_polar, hz'] at hK
  linarith [sq_nonneg (s' 2 - A1 μ (s' 0) (s' 1)), sq_nonneg (s' 3 - A2 μ (s' 0) (s' 1))]

set_option maxHeartbeats 800000 in
private theorem pos_at {μ c R : ℝ} (hc : μ ^ 2 + 2 * μ < 2 * c) (hR : 0 < R)
    (hb : Barr μ (2 * c + μ * (1 - μ)) R) (hp : Cond μ (2 * c + μ * (1 - μ)) R) {s : Phase}
    (hs : s ∈ leftEnergyComponent μ c) (v : Phase) (hv : v ≠ 0)
    (ht : ∑ i, kGradR μ c (rD s) s i * v i = 0) :
    0 < ∑ k, ∑ l, v k * v l * kHessR μ c (rD s) s k l := by
  obtain ⟨hK, hU⟩ := connectedComponentIn_subset _ _ hs
  have hrR := confine hR hb s hs
  obtain ⟨hu, hu2⟩ := u_rel hU
  have hinv : rD s = (rD s)⁻¹⁻¹ := (inv_inv _).symm
  rw [grad_split] at ht
  rw [hess_split]
  rw [K_polar] at hK
  rw [hinv] at ht ⊢
  generalize (rD s)⁻¹ = u at *
  generalize hx : s 0 = x at *
  generalize hy : s 1 = y at *
  have hN : fN μ (2 * c + μ * (1 - μ)) (2 * (x ^ 2 + y ^ 2)) (2 * (x ^ 2 - y ^ 2)) u =
    (s 2 - A1 μ x y) ^ 2 + (s 3 - A2 μ x y) ^ 2 := by linarith
  by_cases hv0 : v 0 = 0 ∧ v 1 = 0
  · obtain ⟨h0, h1⟩ := hv0
    have := vert hv h0 h1
    rw [h0, h1]
    have hH : VH μ c u⁻¹ x y 0 0 = 0 := by simp [VH, Fin.sum_univ_four, L1, L2]
    rw [hH]
    simp only [L1, L2, B1, B2]
    ring_nf
    linarith
  by_cases hz : x ^ 2 + y ^ 2 = 0
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx0 hy0
    have hu1 : u = 1 := by
      have : u ^ 2 = 1 := by linarith [hu2]
      nlinarith
    have hH := VH_eq (x := 0) (y := 0) (a := v 0) (b := v 1) (r := u⁻¹) (inv_pos.mpr hu)
      (by rw [hu1]; norm_num) μ c
    rw [hH, hu1]
    have hS : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases not_and_or.mp hv0 with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    have h5 := mul_pos (by linarith : 0 < 2 * c - μ ^ 2 - 2 * μ) hS
    have e1 : B1 0 0 (v 0) (v 1) = 0 := by simp [B1]
    have e2 : B2 0 0 (v 0) (v 1) = 0 := by simp [B2]
    rw [e1, e2]
    norm_num
    nlinarith [sq_nonneg (v 2 - L1 μ 0 0 (v 0) (v 1)), sq_nonneg (v 3 - L2 μ 0 0 (v 0) (v 1))]
  have hZ : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  obtain ⟨a, b, ha, hb'⟩ : ∃ a b : ℝ, v 0 = x * a - y * b ∧ v 1 = x * b + y * a :=
    ⟨(x * v 0 + y * v 1) / (x ^ 2 + y ^ 2), (x * v 1 - y * v 0) / (x ^ 2 + y ^ 2),
      by field_simp; ring, by field_simp; ring⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hv0 ⟨by rw [ha, hh.1, hh.2]; ring, by rw [hb', hh.1, hh.2]; ring⟩
  obtain ⟨t, k, k', M, hk, hk', hkk, hM, hQ, hpos⟩ := hp (2 * (x ^ 2 + y ^ 2)) (2 * (x ^ 2 - y ^ 2))
    (4 * x * y) u (by linarith) hrR (by ring) hu hu2 (by rw [hN]; positivity) a b hab
  rw [ha, hb'] at ht ⊢
  rw [VG_polar μ c x y a b u hu hu2] at ht
  exact core (by linarith) hk hk' hkk hM hQ hN
    (by rw [B_polar]; ring) ht (VH_polar μ c x y a b u hu hu2) hpos

private theorem crit_aux (μ c R : ℝ) (hc : μ ^ 2 + 2 * μ < 2 * c) (hR : 0 < R)
    (hb : Barr μ (2 * c + μ * (1 - μ)) R) (hp : Cond μ (2 * c + μ * (1 - μ)) R) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  have hU : ∀ s ∈ leftEnergyComponent μ c, s ∈ U := fun s hs => (connectedComponentIn_subset _ _ hs).2
  refine ⟨fun s hs => (leviCivita_smoothAt_of_secondCollisionFree μ c s (hU s hs)).of_le
      (WithTop.coe_le_coe.mpr le_top), fun s hs v hv ht => ?_⟩
  rw [(leviCivita_explicit_derivatives μ c).2.1 s (hU s hs) v v]
  refine pos_at hc hR hb hp hs v hv ?_
  rw [fderiv_eq_sum] at ht
  rw [← ht]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [(leviCivita_explicit_derivatives μ c).1 _ (hU _ hs) i, kGrad]

end

end BirkhoffGlobalSection.PosCrit

open BirkhoffGlobalSection

private theorem solution (μ c R : ℝ)
    (hc : μ ^ 2 + 2 * μ < 2 * c) (hR : 0 < R)
    (hbar : ∀ X Y u : ℝ, X ^ 2 + Y ^ 2 = R ^ 2 → 0 < u → u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 →
      ((1 - μ) * (1 + R ^ 3 / 2) + μ * R / 2 * (1 + R ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * R / 2) < 0)
    (hpos : ∀ r X Y u : ℝ, 0 < r → r < R → X ^ 2 + Y ^ 2 = r ^ 2 → 0 < u →
      u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 →
      0 ≤ ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2) →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ∃ t k k' M : ℝ, 0 < k ∧ 0 < k' ∧ 1 ≤ k * k' ∧ 0 ≤ M ∧
        9 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 ≤ M ^ 2 ∧
        0 < ((2 * c + μ * (1 - μ)) / 2 - 15 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
          + (1 - u ^ 3) * (14 * r ^ 2 - 10 * X) + 12 * (r ^ 2 - X) ^ 2 * u ^ 5)) * a ^ 2
          + 2 * ((-μ * (3 * (1 - u ^ 3) + 6 * (r ^ 2 - X) * u ^ 5)) * Y) * a * b
          + ((2 * c + μ * (1 - μ)) / 2 - 3 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
          + (1 - u ^ 3) * (2 * r ^ 2 + 2 * X) + 12 * Y ^ 2 * u ^ 5)) * b ^ 2
          + r * (2 * t * (a * (3 / 2 * (1 - μ) * r ^ 2 + μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u + 2 * (r ^ 2 - X) * (1 - u ^ 3)) - (2 * c + μ * (1 - μ)) / 2)
            + b * (μ * (1 - u ^ 3) * Y))
            - t ^ 2 * ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2))
          - M * (k * r / 2 + k' * ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2))) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  BirkhoffGlobalSection.PosCrit.crit_aux μ c R hc hR hbar hpos

end

namespace BirkhoffGlobalSection

/-- A sufficient condition for convexity of the selected component, stated in the position variables only.
`X + iY` is the position relative to the primary at `(-μ, 0)`, `r` its modulus, and `u` the inverse
distance to the other primary. The first bound excludes the circle `r = R`; the second is required inside it,
at positions allowed by the energy. -/
theorem positive_tangential_hessian_of_position_bound (μ c R : ℝ)
    (hc : μ ^ 2 + 2 * μ < 2 * c) (hR : 0 < R)
    (hbar : ∀ X Y u : ℝ, X ^ 2 + Y ^ 2 = R ^ 2 → 0 < u → u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 →
      ((1 - μ) * (1 + R ^ 3 / 2) + μ * R / 2 * (1 + R ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * R / 2) < 0)
    (hpos : ∀ r X Y u : ℝ, 0 < r → r < R → X ^ 2 + Y ^ 2 = r ^ 2 → 0 < u →
      u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 →
      0 ≤ ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2) →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ∃ t k k' M : ℝ, 0 < k ∧ 0 < k' ∧ 1 ≤ k * k' ∧ 0 ≤ M ∧
        9 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 ≤ M ^ 2 ∧
        0 < ((2 * c + μ * (1 - μ)) / 2 - 15 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
          + (1 - u ^ 3) * (14 * r ^ 2 - 10 * X) + 12 * (r ^ 2 - X) ^ 2 * u ^ 5)) * a ^ 2
          + 2 * ((-μ * (3 * (1 - u ^ 3) + 6 * (r ^ 2 - X) * u ^ 5)) * Y) * a * b
          + ((2 * c + μ * (1 - μ)) / 2 - 3 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
          + (1 - u ^ 3) * (2 * r ^ 2 + 2 * X) + 12 * Y ^ 2 * u ^ 5)) * b ^ 2
          + r * (2 * t * (a * (3 / 2 * (1 - μ) * r ^ 2 + μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u + 2 * (r ^ 2 - X) * (1 - u ^ 3)) - (2 * c + μ * (1 - μ)) / 2)
            + b * (μ * (1 - u ^ 3) * Y))
            - t ^ 2 * ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2))
          - M * (k * r / 2 + k' * ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2))) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  first
  | exact _root_.solution μ c R hc hR hbar hpos
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
