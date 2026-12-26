import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_mono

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
# Convexity for `μ ≥ 1/2` and `c ≥ 14/5`
-/

namespace BirkhoffGlobalSection.HessHalf

open BirkhoffGlobalSection BirkhoffGlobalSection.TangentialHessian BirkhoffGlobalSection.HessMono

noncomputable section

/-- Comparison with the collinear position, first derivative-free part. -/
private theorem comp1 {t δ m : ℝ} (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2 * t)
    (hm : 0 < m) (hm2 : m ^ 2 = (1 - 2 * t) ^ 2 + 4 * δ) :
    1 - 2 * t ≤ m ∧ m ≤ 1 + 2 * t ∧ (1 - 2 * t) * m ≤ 1 := by
  have h1 : 1 - 2 * t ≤ m := by nlinarith
  have h2 : m ≤ 1 + 2 * t := by nlinarith
  exact ⟨h1, h2, by nlinarith⟩

private theorem comp2 {t δ m i : ℝ} (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2 * t)
    (hm : 0 < m) (hm2 : m ^ 2 = (1 - 2 * t) ^ 2 + 4 * δ) (hi : i * (1 - 2 * t) = 1) :
    1 / m + 2 * δ ≤ i := by
  obtain ⟨h1, h2, h3⟩ := comp1 ht ht8 hδ hδ2 hm hm2
  have ha : 0 < 1 - 2 * t := by linarith
  have e : i = 1 / (1 - 2 * t) := by field_simp; linarith
  set a := 1 - 2 * t with hadef
  have hd : 2 * δ = (m - a) * (m + a) / 2 := by linarith [hm2, (by ring : (m - a) * (m + a) = m ^ 2 - a ^ 2)]
  have k : a * m * (m + a) ≤ 2 := by
    have : m + a ≤ 2 := by linarith
    nlinarith [mul_pos ha hm]
  have : i - 1 / m - 2 * δ = (m - a) * (2 - a * m * (m + a)) / (2 * (a * m)) := by
    rw [hd, e]; field_simp
  have h0 : 0 ≤ (m - a) * (2 - a * m * (m + a)) / (2 * (a * m)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

private theorem comp3 {t δ m i : ℝ} (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2 * t)
    (hm : 0 < m) (hm2 : m ^ 2 = (1 - 2 * t) ^ 2 + 4 * δ) (hi : i * (1 - 2 * t) = 1) :
    6 * δ + (1 + 6 * t) / m ^ 3 ≤ (1 + 6 * t) * i ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := comp1 ht ht8 hδ hδ2 hm hm2
  have ha : 0 < 1 - 2 * t := by linarith
  have e : i = 1 / (1 - 2 * t) := by field_simp; linarith
  set a := 1 - 2 * t with hadef
  have hd : 6 * δ = 3 / 2 * ((m - a) * (m + a)) := by
    linarith [hm2, (by ring : (m - a) * (m + a) = m ^ 2 - a ^ 2)]
  have hp : 0 < a * m := mul_pos ha hm
  have k : 3 / 2 * (m + a) * (a * m) ^ 3 ≤ (1 + 6 * t) * (m ^ 2 + m * a + a ^ 2) := by
    have h4 : m + a ≤ 2 := by linarith
    have h5 : (a * m) ^ 3 ≤ a * m := by
      have : (a * m) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h6 : 3 / 2 * (m + a) * (a * m) ^ 3 ≤ 3 * (a * m) := by
      have : 3 / 2 * (m + a) * (a * m) ^ 3 ≤ 3 * (a * m) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h7 : 3 * (a * m) ≤ m ^ 2 + m * a + a ^ 2 := by nlinarith [sq_nonneg (m - a)]
    nlinarith [mul_nonneg ht (by positivity : 0 ≤ m ^ 2 + m * a + a ^ 2)]
  have : (1 + 6 * t) * i ^ 3 - (1 + 6 * t) / m ^ 3 - 6 * δ =
      (m - a) * ((1 + 6 * t) * (m ^ 2 + m * a + a ^ 2) - 3 / 2 * (m + a) * (a * m) ^ 3) / (a * m) ^ 3 := by
    rw [hd, e]; field_simp; ring
  have h0 := div_nonneg (mul_nonneg (by linarith : 0 ≤ m - a) (sub_nonneg.mpr k)) (by positivity : 0 ≤ (a * m) ^ 3)
  linarith

private theorem confine_num {μ : ℝ} (h0 : 1 / 2 ≤ μ) (h1 : μ ≤ 1) :
    (1 - μ) - (28 / 5 - μ ^ 2) * (1 / 8) + 4 * (1 / 8) ^ 3 + 2 * μ * (1 / 8) * (4 / 3 - 1 / 4) < 0 := by
  nlinarith

private theorem i_bounds {t i : ℝ} (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8) (hi : i * (1 - 2 * t) = 1) :
    i ≤ 1 + 2 * t + 16 / 3 * t ^ 2 ∧ (1 + 6 * t) * i ^ 3 ≤ 1 + 12 * t + 211 / 2 * t ^ 2 := by
  have ha : 0 < 1 - 2 * t := by linarith
  have e : i = 1 / (1 - 2 * t) := by field_simp; linarith
  refine ⟨?_, ?_⟩
  · rw [e, div_le_iff₀ ha]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 / 8 - t)]
  · rw [e, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 0 ≤ t ^ 2 * (1 / 8 - t) := mul_nonneg (sq_nonneg t) (by linarith)
    have h2 : 0 ≤ t ^ 3 * (1 / 8 - t) := mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ t ^ 4 * (1 / 8 - t) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg t]

/-- One choice of the weight `k` on a range of `t`. -/
private theorem weight {k w t N E : ℝ} (hk : 0 < k) (hw : w ^ 2 = t * N)
    (h : 6 * (k * t + N / k) < E) (ht : 0 ≤ t) (hN : 0 ≤ N) : 12 * w < E := by
  have h2 : 2 * w ≤ k * t + N / k := by
    have hs : 0 ≤ k * t + N / k := by positivity
    have : (2 * w) ^ 2 ≤ (k * t + N / k) ^ 2 := by
      have e : (k * t + N / k) ^ 2 - (2 * w) ^ 2 = (k * t - N / k) ^ 2 := by
        rw [mul_pow, hw]; field_simp; ring
      nlinarith [sq_nonneg (k * t - N / k)]
    exact le_of_sq_le_sq this hs
  linarith

/-- The scalar inequality behind the convexity bound. -/
private theorem scalar {μ t N w : ℝ} (h0 : 1 / 2 ≤ μ) (h1 : μ ≤ 1) (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8)
    (hN0 : 0 ≤ N) (hw : w ^ 2 = t * N)
    (hN : N ≤ (1 - μ) - (28 / 5 - μ ^ 2) * t + 4 * t ^ 3 + 2 * μ * t * (1 + 16 / 3 * t ^ 2)) :
    12 * w < 28 / 5 - μ ^ 2 - 60 * t ^ 2 - 2 * μ * (1 + 12 * t + 211 / 2 * t ^ 2) := by
  have hc : 0 ≤ (μ - 1 / 2) * (1 - μ) := mul_nonneg (by linarith) (by linarith)
  have hct : 0 ≤ (μ - 1 / 2) * (1 - μ) * t := mul_nonneg hc ht
  -- the inequality is concave in `μ`; its two endpoint polynomials are positive
  have fin : ∀ k : ℝ, 0 < k →
      (0 < 28 / 5 - 1 / 4 - 60 * t ^ 2 - (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + (1 / 2 - (28 / 5 - 1 / 4) * t + 4 * t ^ 3 + t * (1 + 16 / 3 * t ^ 2)) / k)) →
      (0 < 28 / 5 - 1 - 60 * t ^ 2 - 2 * (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + (0 - (28 / 5 - 1) * t + 4 * t ^ 3 + 2 * t * (1 + 16 / 3 * t ^ 2)) / k)) →
      12 * w < 28 / 5 - μ ^ 2 - 60 * t ^ 2 - 2 * μ * (1 + 12 * t + 211 / 2 * t ^ 2) := by
    intro k hk e1 e2
    refine weight hk hw ?_ ht hN0
    have hNk : N / k ≤ ((1 - μ) - (28 / 5 - μ ^ 2) * t + 4 * t ^ 3
        + 2 * μ * t * (1 + 16 / 3 * t ^ 2)) / k := div_le_div_of_nonneg_right hN hk.le
    rw [div_eq_mul_inv] at e1 e2 hNk
    rw [div_eq_mul_inv _ k] at hNk
    have hkc : 0 ≤ (μ - 1 / 2) * (1 - μ) * t * k⁻¹ := mul_nonneg hct (inv_nonneg.mpr hk.le)
    rw [div_eq_mul_inv]
    have q1 := mul_nonneg (by linarith : 0 ≤ 2 * (1 - μ)) e1.le
    have q2 := mul_nonneg (by linarith : 0 ≤ 2 * μ - 1) e2.le
    have key : 0 < (2 * (1 - μ)) * (28 / 5 - 1 / 4 - 60 * t ^ 2 - (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + (1 / 2 - (28 / 5 - 1 / 4) * t + 4 * t ^ 3 + t * (1 + 16 / 3 * t ^ 2)) * k⁻¹))
        + (2 * μ - 1) * (28 / 5 - 1 - 60 * t ^ 2 - 2 * (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + (0 - (28 / 5 - 1) * t + 4 * t ^ 3 + 2 * t * (1 + 16 / 3 * t ^ 2)) * k⁻¹)) := by
      rcases h1.eq_or_lt with h | h
      · have h' : 2 * (1 - μ) = 0 := by rw [h]; norm_num
        have h'' : 2 * μ - 1 = 1 := by rw [h]; norm_num
        rw [h', h'', zero_mul, one_mul, zero_add]; exact e2
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) e1) q2
    have id : 28 / 5 - μ ^ 2 - 60 * t ^ 2 - 2 * μ * (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + ((1 - μ) - (28 / 5 - μ ^ 2) * t + 4 * t ^ 3
        + 2 * μ * t * (1 + 16 / 3 * t ^ 2)) * k⁻¹) =
        (2 * (1 - μ)) * (28 / 5 - 1 / 4 - 60 * t ^ 2 - (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + (1 / 2 - (28 / 5 - 1 / 4) * t + 4 * t ^ 3 + t * (1 + 16 / 3 * t ^ 2)) * k⁻¹))
        + (2 * μ - 1) * (28 / 5 - 1 - 60 * t ^ 2 - 2 * (1 + 12 * t + 211 / 2 * t ^ 2)
        - 6 * (k * t + (0 - (28 / 5 - 1) * t + 4 * t ^ 3 + 2 * t * (1 + 16 / 3 * t ^ 2)) * k⁻¹))
        + (μ - 1 / 2) * (1 - μ) + 6 * ((μ - 1 / 2) * (1 - μ) * t * k⁻¹) := by ring
    linarith
  rcases le_total t (7 / 100) with h | h
  · refine fin 1 one_pos ?_ ?_ <;>
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h), mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h)]
  rcases le_total t (1014 / 10000) with h' | h'
  · refine fin (1 / 2) (by norm_num) ?_ ?_ <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'),
        mul_nonneg ht (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'))]
  · refine fin (7 / 20) (by norm_num) ?_ ?_ <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr ht8),
        mul_nonneg ht (mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr ht8))]

/-! ## Geometry -/

private theorem sec_split (s : Phase) : secondCollisionDistanceSq s =
    (1 - 2 * zNormSq s) ^ 2 + 4 * (2 * s 1 ^ 2) := by
  unfold secondCollisionDistanceSq zNormSq; ring

private theorem K_formula (μ c : ℝ) (s : Phase) :
    leviCivitaHamiltonian μ c s = ((s 2 - A1 μ (s 0) (s 1)) ^ 2 + (s 3 - A2 μ (s 0) (s 1)) ^ 2) / 2
      - ((1 - μ) - (2 * c - μ ^ 2) * zNormSq s + 4 * zNormSq s ^ 3
        + 2 * μ * zNormSq s * (1 / rD s + 2 * (2 * s 1 ^ 2) - 2 * zNormSq s)) / 2 := by
  unfold leviCivitaHamiltonian rD zNormSq wNormSq A1 A2; ring

/-- Upper bound for twice the kinetic energy in terms of `|z|²` alone. -/
private theorem radius_le {μ i : ℝ} (hμ : 0 ≤ μ) {s : Phase} (hU : 0 < secondCollisionDistanceSq s)
    (ht8 : zNormSq s ≤ 1 / 8) (hi : i * (1 - 2 * zNormSq s) = 1) :
    1 / rD s + 2 * (2 * s 1 ^ 2) - 2 * zNormSq s ≤ i - 2 * zNormSq s := by
  have ht : 0 ≤ zNormSq s := by unfold zNormSq; positivity
  have hm : 0 < rD s := Real.sqrt_pos.mpr hU
  have hm2 : rD s ^ 2 = (1 - 2 * zNormSq s) ^ 2 + 4 * (2 * s 1 ^ 2) := by
    rw [rD, Real.sq_sqrt hU.le, sec_split]
  have := comp2 ht ht8 (by positivity) (by unfold zNormSq; nlinarith [sq_nonneg (s 0)]) hm hm2 hi
  linarith

private theorem barrier {μ : ℝ} (h0 : 1 / 2 ≤ μ) (h1 : μ ≤ 1) {s : Phase}
    (hU : 0 < secondCollisionDistanceSq s) (hZ : zNormSq s = 1 / 8) :
    0 < leviCivitaHamiltonian μ (14 / 5) s := by
  have hr := radius_le (μ := μ) (i := 4 / 3) (by linarith) hU hZ.le (by rw [hZ]; norm_num)
  rw [K_formula]
  rw [hZ] at hr ⊢
  have hn := confine_num h0 h1
  have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2 * μ * (1 / 8))
  nlinarith [sq_nonneg (s 2 - A1 μ (s 0) (s 1)), sq_nonneg (s 3 - A2 μ (s 0) (s 1))]

private theorem confine {μ : ℝ} (h0 : 1 / 2 ≤ μ) (h1 : μ ≤ 1) :
    ∀ s ∈ leftEnergyComponent μ (14 / 5), zNormSq s ≤ 1 / 8 := by
  intro s hs
  by_contra hlt
  push Not at hlt
  have hne : (leftEnergyComponent μ (14 / 5)).Nonempty := ⟨s, hs⟩
  have hbase : leftCollisionPoint μ ∈ leftEnergyComponent μ (14 / 5) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hpre : IsPreconnected (leftEnergyComponent μ (14 / 5)) := isPreconnected_connectedComponentIn
  have hcont : Continuous zNormSq := by unfold zNormSq; fun_prop
  have hiv := hpre.intermediate_value hbase hs hcont.continuousOn
  have hz0 : zNormSq (leftCollisionPoint μ) = 0 := by simp [zNormSq, leftCollisionPoint]
  rw [hz0] at hiv
  obtain ⟨s', hs', hz'⟩ := hiv ⟨by norm_num, hlt.le⟩
  have hK := connectedComponentIn_subset _ _ hs'
  have := barrier h0 h1 hK.2 hz'
  linarith [hK.1]

end

end BirkhoffGlobalSection.HessHalf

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
# Convexity for `1/2 ≤ μ < 1`, `c = 14/5`
-/

namespace BirkhoffGlobalSection.HessFin

open BirkhoffGlobalSection BirkhoffGlobalSection.TangentialHessian BirkhoffGlobalSection.HessMono
  BirkhoffGlobalSection.HessHalf BirkhoffGlobalSection.HessPot

noncomputable section

private theorem mag_le {u1 u2 E1 E2 t N S w : ℝ} (hN : N = u1 ^ 2 + u2 ^ 2) (hw0 : 0 ≤ w) (hS0 : 0 ≤ S)
    (hw2 : w ^ 2 = t * N) (hB : E1 ^ 2 + E2 ^ 2 ≤ 144 * t * S ^ 2) :
    u1 * E1 + u2 * E2 ≤ 12 * w * S := by
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  have hcs : (u1 * E1 + u2 * E2) ^ 2 ≤ N * (E1 ^ 2 + E2 ^ 2) := by
    rw [hN]; nlinarith [sq_nonneg (u1 * E2 - u2 * E1)]
  have := mul_le_mul_of_nonneg_left hB hN0
  have e : (12 * w * S) ^ 2 = N * (144 * t * S ^ 2) := by
    rw [mul_pow, mul_pow, hw2]; ring
  rw [e]; exact hcs.trans this

/-- Assembly of the bounds; `l1`, `l2` vanish with the horizontal part. -/
private theorem finish {v : Phase} (hv : v ≠ 0) {l1 l2 P H F W : ℝ}
    (hl : v 0 = 0 → v 1 = 0 → l1 = 0 ∧ l2 = 0)
    (hP : P ≤ W * (v 0 ^ 2 + v 1 ^ 2)) (hF : W < F) (hH : F * (v 0 ^ 2 + v 1 ^ 2) ≤ H) :
    0 < (v 2 - l1) ^ 2 + (v 3 - l2) ^ 2 - P + H := by
  by_cases h : v 0 = 0 ∧ v 1 = 0
  · obtain ⟨e1, e2⟩ := hl h.1 h.2
    rw [h.1, h.2] at hP hH
    have hP' : P ≤ 0 := by simpa using hP
    have hH' : 0 ≤ H := by simpa using hH
    rw [e1, e2, sub_zero, sub_zero]
    have h2 : 0 < v 2 ^ 2 + v 3 ^ 2 := by
      by_contra hh
      have h3 : v 2 ^ 2 = 0 := by linarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      have h4 : v 3 ^ 2 = 0 := by linarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
      have h4 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
      exact hv (funext fun i => by fin_cases i <;> simp [h3, h4, h.1, h.2])
    linarith
  · have hS : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases not_and_or.mp h with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    have := mul_lt_mul_of_pos_right hF hS
    linarith [sq_nonneg (v 2 - l1), sq_nonneg (v 3 - l2)]

set_option maxHeartbeats 1000000 in
private theorem full_pos {μ : ℝ} (h0 : 1 / 2 ≤ μ) (h1 : μ < 1) {s : Phase}
    (hs : s ∈ leftEnergyComponent μ (14 / 5)) (v : Phase) (hv : v ≠ 0) :
    0 < ∑ k, ∑ l, v k * v l * kHess μ (14 / 5) s k l := by
  obtain ⟨hK, hU⟩ := connectedComponentIn_subset _ _ hs
  have ht8 := confine h0 h1.le s hs
  show 0 < ∑ k, ∑ l, v k * v l * kHessR μ (14 / 5) (rD s) s k l
  rw [hess_split]
  have hm : 0 < rD s := Real.sqrt_pos.mpr hU
  have hmD : rD s ^ 2 = (2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2 := by
    rw [rD, Real.sq_sqrt hU.le]; rfl
  have hVH := VH_ge (μ := μ) (c := 14 / 5) (a := v 0) (b := v 1) (by linarith) hm hmD
  have hBsq := B_sq (s 0) (s 1) (v 0) (v 1)
  rw [K_formula] at hK
  have hm2 : rD s ^ 2 = (1 - 2 * zNormSq s) ^ 2 + 4 * (2 * s 1 ^ 2) := by
    rw [rD, Real.sq_sqrt hU.le, sec_split]
  have ht : 0 ≤ zNormSq s := by unfold zNormSq; positivity
  have hδ2 : 2 * s 1 ^ 2 ≤ 2 * zNormSq s := by unfold zNormSq; nlinarith [sq_nonneg (s 0)]
  have hne : 1 - 2 * zNormSq s ≠ 0 := by linarith
  have hi : (1 - 2 * zNormSq s)⁻¹ * (1 - 2 * zNormSq s) = 1 := inv_mul_cancel₀ hne
  have hr := radius_le (μ := μ) (by linarith) hU ht8 hi
  have hc3 := comp3 ht ht8 (by positivity) hδ2 hm hm2 hi
  obtain ⟨hi1, hi3⟩ := i_bounds ht ht8 hi
  have hZ : s 0 ^ 2 + s 1 ^ 2 = zNormSq s := rfl
  rw [hZ] at hVH hBsq
  generalize rD s = m at *
  generalize (1 - 2 * zNormSq s)⁻¹ = i at *
  generalize zNormSq s = t at *
  generalize VH μ (14 / 5) m (s 0) (s 1) (v 0) (v 1) = H at *
  generalize B1 (s 0) (s 1) (v 0) (v 1) = E1 at *
  generalize B2 (s 0) (s 1) (v 0) (v 1) = E2 at *
  set u1 := s 2 - A1 μ (s 0) (s 1)
  set u2 := s 3 - A2 μ (s 0) (s 1)
  set S := v 0 ^ 2 + v 1 ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set N := u1 ^ 2 + u2 ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hNle : N ≤ (1 - μ) - (28 / 5 - μ ^ 2) * t + 4 * t ^ 3 + 2 * μ * t * (1 + 16 / 3 * t ^ 2) := by
    have := mul_le_mul_of_nonneg_left (hr.trans (by linarith : i - 2 * t ≤ 1 + 16 / 3 * t ^ 2))
      (by positivity : 0 ≤ 2 * μ * t)
    linarith
  have hw := scalar h0 h1.le ht ht8 hN0 (Real.sq_sqrt (mul_nonneg ht hN0)) hNle
  set w := Real.sqrt (t * N) with hwdef
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = t * N := Real.sq_sqrt (mul_nonneg ht hN0)
  have huE : u1 * E1 + u2 * E2 ≤ 12 * w * S := mag_le hN hw0 hS0 hw2 hBsq
  have hc : 2 * μ * (6 * (2 * s 1 ^ 2) + (1 + 6 * t) / m ^ 3) ≤
      2 * μ * (1 + 12 * t + 211 / 2 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (hc3.trans hi3) (by linarith)
  refine finish hv (fun ha hb => by simp [ha, hb, L1, L2]) huE hw ?_
  refine le_trans ?_ hVH
  refine mul_le_mul_of_nonneg_right ?_ hS0
  linarith

private theorem half_aux (μ : ℝ) (h0 : 1 / 2 ≤ μ) (h1 : μ < 1) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (14 / 5))
      (leftEnergyComponent μ (14 / 5)) := by
  have hU : ∀ s ∈ leftEnergyComponent μ (14 / 5), s ∈ U := fun s hs =>
    (connectedComponentIn_subset _ _ hs).2
  refine ⟨fun s hs => (leviCivita_smoothAt_of_secondCollisionFree μ _ s (hU s hs)).of_le
      (WithTop.coe_le_coe.mpr le_top), fun s hs v hv _ => ?_⟩
  rw [(leviCivita_explicit_derivatives μ _).2.1 s (hU s hs) v v]
  exact full_pos h0 h1 hs v hv

private theorem hi_aux (μ c : ℝ) (h0 : 1 / 2 ≤ μ) (h1 : μ < 1) (hc : 14 / 5 ≤ c) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  positive_tangential_hessian_mono μ (14 / 5) c h1 hc (half_aux μ h0 h1)

end

end BirkhoffGlobalSection.HessFin

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : 14 / 5 ≤ c) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) :=
  BirkhoffGlobalSection.HessFin.hi_aux μ c hμhalf hμ1 hc

end

namespace BirkhoffGlobalSection

/-- Convexity on the light-primary side: for `1/2 ≤ μ < 1` and every `c ≥ 14/5`, the Levi-Civita
Hamiltonian has positive tangential Hessian along the selected component. -/
theorem positive_tangential_hessian_of_half_le (μ c : ℝ)
    (hμhalf : 1 / 2 ≤ μ) (hμ1 : μ < 1) (hc : 14 / 5 ≤ c) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by
  first
  | exact _root_.solution μ c hμhalf hμ1 hc
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
