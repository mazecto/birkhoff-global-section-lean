import Definitions.Def_BirkhoffGlobalSection
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Theorems.Thm_BirkhoffGlobalSection_left_component_radial_interior_negative
import Theorems.Thm_BirkhoffGlobalSection_left_component_position_radius_lt_one
import Mathlib

section




namespace BirkhoffGlobalSection

open Set

private theorem left_component_velocity_fibre_aux (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (D W : ℝ → ℝ → ℝ)
    (hD : ∀ x y, D x y = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2)
    (hW : ∀ x y, W x y = (2 * (x ^ 2 + y ^ 2) * y + μ * y) ^ 2 +
      (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x) ^ 2 - 2 * c * (x ^ 2 + y ^ 2) + (1 - μ) +
      2 * μ * (x ^ 2 + y ^ 2) / Real.sqrt (D x y)) :
    (∀ s ∈ leftEnergyComponent μ c,
      ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) s 0 = 0 ∧
        hamiltonianVectorField (leviCivitaHamiltonian μ c) s 1 = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * s 0) (t * s 1) ∧ 0 < W (t * s 0) (t * s 1)) ∧
    ∀ x y e₀ e₁ : ℝ, e₀ ^ 2 + e₁ ^ 2 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * x) (t * y) ∧ 0 < W (t * x) (t * y)) →
      (![x, y, 2 * (x ^ 2 + y ^ 2) * y + μ * y + Real.sqrt (W x y) * e₀,
        -(2 * (x ^ 2 + y ^ 2) * x) + μ * x + Real.sqrt (W x y) * e₁] : Phase) ∈
        leftEnergyComponent μ c := by
  -- the Hamiltonian in terms of the velocity
  have hK : ∀ s : Phase, leviCivitaHamiltonian μ c s =
      ((s 2 - (2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 + μ * s 1)) ^ 2 +
        (s 3 - (-(2 * (s 0 ^ 2 + s 1 ^ 2) * s 0) + μ * s 0)) ^ 2 - W (s 0) (s 1)) / 2 := by
    intro s
    have e : secondCollisionDistanceSq s = D (s 0) (s 1) := by rw [hD]; rfl
    simp only [leviCivitaHamiltonian, wNormSq, zNormSq, e, hW]; ring
  have hD' : ∀ s : Phase, secondCollisionDistanceSq s = D (s 0) (s 1) := fun s => by rw [hD]; rfl
  have hW0 : W 0 0 = 1 - μ := by rw [hW]; simp
  have hD0 : D 0 0 = 1 := by rw [hD]; norm_num
  constructor
  · intro s hs hne t ht
    have hsl : s ∈ regularEnergyLocus μ c := connectedComponentIn_subset _ _ hs
    obtain ⟨ρ, hρ, hrad⟩ := left_component_position_radius_lt_one μ c hμ0 hμ1 hc
    have hab : (2 * (s 0 ^ 2 - s 1 ^ 2)) ^ 2 + (4 * s 0 * s 1) ^ 2 < 1 := by
      have := hrad s hs
      simp [leviCivitaPosition] at this
      linarith
    refine ⟨?_, ?_⟩
    · set a := 2 * (s 0 ^ 2 - s 1 ^ 2) with ha
      have ha1 : a < 1 := by nlinarith [sq_nonneg (4 * s 0 * s 1)]
      have hT : t ^ 2 * a < 1 := by
        have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        rcases le_or_gt a 0 with h | h
        · nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 h)]
        · nlinarith [mul_nonneg (sub_nonneg.2 h1) h.le]
      rw [hD, show 2 * ((t * s 0) ^ 2 - (t * s 1) ^ 2) - 1 = t ^ 2 * a - 1 by rw [ha]; ring]
      have : 0 < (t ^ 2 * a - 1) ^ 2 := by
        have : t ^ 2 * a - 1 ≠ 0 := by linarith
        positivity
      nlinarith [sq_nonneg (4 * (t * s 0) * (t * s 1))]
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, zero_mul, zero_mul, hW0]; linarith
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', one_mul, one_mul]
        have h1 := hK s
        rw [hsl.1] at h1
        obtain ⟨v0, v1⟩ := leviCivita_position_velocity μ c s hsl.2
        rw [v0, v1] at hne
        set p := s 2 - (2 * (s 0 ^ 2 + s 1 ^ 2) * s 1 + μ * s 1)
        set q := s 3 - (-(2 * (s 0 ^ 2 + s 1 ^ 2) * s 0) + μ * s 0)
        have h2 : 0 < p ^ 2 + q ^ 2 := by
          by_cases hp : p = 0
          · have : q ≠ 0 := fun hq => hne ⟨hp, hq⟩
            positivity
          · positivity
        linarith
      · -- strictly inside
        have hs0 : 0 < zNormSq s + wNormSq s := by
          by_contra hcon
          push Not at hcon
          simp only [zNormSq, wNormSq] at hcon
          have a0 := sq_nonneg (s 0)
          have a1 := sq_nonneg (s 1)
          have a2 := sq_nonneg (s 2)
          have a3 := sq_nonneg (s 3)
          have b0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a0)
          have b1 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a1)
          have b2 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a2)
          have b3 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a3)
          have h1 := hK s
          rw [hsl.1, b0, b1, b2, b3, hW0] at h1
          norm_num at h1
          linarith
        set N := Real.sqrt (zNormSq s + wNormSq s)
        have hN0 : 0 < N := Real.sqrt_pos.2 hs0
        have hN2 : N ^ 2 = zNormSq s + wNormSq s := Real.sq_sqrt hs0.le
        have h1 := left_component_radial_interior_negative μ c hμ0 hμ1 hc (N⁻¹ • s) (by
          show (N⁻¹ * s 0) ^ 2 + (N⁻¹ * s 1) ^ 2 + ((N⁻¹ * s 2) ^ 2 + (N⁻¹ * s 3) ^ 2) = 1
          simp only [zNormSq, wNormSq] at hN2
          field_simp; linarith) N hN0
          (by
            have : (fun i => N * (N⁻¹ • s) i) = s := by
              ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
            rw [this]; exact hs) (t * N) (mul_pos h hN0) (by nlinarith)
        have h2 : (fun i => t * N * (N⁻¹ • s) i) = fun i => t * s i := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
        rw [h2, hK] at h1
        nlinarith [sq_nonneg (t * s 2 - (2 * ((t * s 0) ^ 2 + (t * s 1) ^ 2) * (t * s 1) + μ * (t * s 1))),
          sq_nonneg (t * s 3 - (-(2 * ((t * s 0) ^ 2 + (t * s 1) ^ 2) * (t * s 0)) + μ * (t * s 0)))]
  · intro x y e₀ e₁ he hray
    let L : ℝ → ℝ → ℝ → ℝ → Phase := fun x y e₀ e₁ =>
      ![x, y, 2 * (x ^ 2 + y ^ 2) * y + μ * y + Real.sqrt (W x y) * e₀,
        -(2 * (x ^ 2 + y ^ 2) * x) + μ * x + Real.sqrt (W x y) * e₁]
    have hL : ∀ x y e₀ e₁, e₀ ^ 2 + e₁ ^ 2 = 1 → 0 < D x y → 0 < W x y →
        L x y e₀ e₁ ∈ regularEnergyLocus μ c := by
      intro x y e₀ e₁ he h1 h2
      refine ⟨?_, by rw [hD']; exact h1⟩
      rw [hK]
      have h3 := Real.sq_sqrt h2.le
      show ((2 * (x ^ 2 + y ^ 2) * y + μ * y + Real.sqrt (W x y) * e₀ -
        (2 * (x ^ 2 + y ^ 2) * y + μ * y)) ^ 2 + (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x +
          Real.sqrt (W x y) * e₁ - (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x)) ^ 2 - W x y) / 2 = 0
      linear_combination (Real.sqrt (W x y) ^ 2 / 2) * he + (1 / 2) * h3
    -- first path: the segment
    let p : ℝ → Phase := fun t => L (t * x) (t * y) e₀ e₁
    have hp : ContinuousOn p (Icc 0 1) := by
      have hDc : Continuous fun t => D (t * x) (t * y) := by simp only [hD]; fun_prop
      have hWc : ContinuousOn (fun t => W (t * x) (t * y)) (Icc 0 1) := by
        have h1 : ContinuousOn (fun t => 2 * μ * ((t * x) ^ 2 + (t * y) ^ 2) /
            Real.sqrt (D (t * x) (t * y))) (Icc 0 1) :=
          ContinuousOn.div (by fun_prop) (hDc.sqrt.continuousOn) fun t ht =>
            (Real.sqrt_pos.2 (hray t ht).1).ne'
        simp only [hW (_ * x)]
        exact ContinuousOn.add (by fun_prop) h1
      have hWs := hWc.sqrt
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact (by fun_prop : Continuous fun t : ℝ => t * x).continuousOn
      · exact (by fun_prop : Continuous fun t : ℝ => t * y).continuousOn
      · exact ((by fun_prop : Continuous fun t : ℝ =>
          2 * ((t * x) ^ 2 + (t * y) ^ 2) * (t * y) + μ * (t * y)).continuousOn).add
          (hWs.mul continuousOn_const)
      · exact ((by fun_prop : Continuous fun t : ℝ =>
          -(2 * ((t * x) ^ 2 + (t * y) ^ 2) * (t * x)) + μ * (t * x)).continuousOn).add
          (hWs.mul continuousOn_const)
    -- second path: the circle over the origin
    let q : ℝ → Phase := fun θ => L 0 0 (Real.cos θ) (Real.sin θ)
    have hq : Continuous q := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.add (continuous_const.mul Real.continuous_cos)
      · exact continuous_const.add (continuous_const.mul Real.continuous_sin)
    obtain ⟨θ, h1, h2⟩ : ∃ θ, Real.cos θ = e₀ ∧ Real.sin θ = e₁ := by
      have hn : ‖(⟨e₀, e₁⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, show e₀ * e₀ + e₁ * e₁ = 1 by linarith,
          Real.sqrt_one]
      refine ⟨Complex.arg ⟨e₀, e₁⟩, ?_, ?_⟩
      · have := Complex.norm_mul_cos_arg (⟨e₀, e₁⟩ : ℂ)
        rwa [hn, one_mul] at this
      · have := Complex.norm_mul_sin_arg (⟨e₀, e₁⟩ : ℂ)
        rwa [hn, one_mul] at this
    have hcommon : q θ = p 0 := by simp only [q, p, h1, h2, zero_mul]
    have hpre : IsPreconnected (range q ∪ p '' Icc 0 1) :=
      IsPreconnected.union (q θ) ⟨θ, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, hcommon.symm⟩
        (isPreconnected_range hq) (isPreconnected_Icc.image p hp)
    have hstart : leftCollisionPoint μ ∈ range q ∪ p '' Icc 0 1 := by
      left; refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp [q, L, leftCollisionPoint, hW0]
    have hsub : range q ∪ p '' Icc 0 1 ⊆ regularEnergyLocus μ c := by
      rintro _ (⟨θ, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hL _ _ _ _ (Real.cos_sq_add_sin_sq θ) (by rw [hD0]; norm_num) (by rw [hW0]; linarith)
      · exact hL _ _ _ _ he (hray t ht).1 (hray t ht).2
    have h3 := hpre.subset_connectedComponentIn hstart hsub
      (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have h4 : p 1 = L x y e₀ e₁ := by simp only [p, one_mul]
    rw [h4] at h3; exact h3

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (D W : ℝ → ℝ → ℝ)
    (hD : ∀ x y, D x y = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2)
    (hW : ∀ x y, W x y = (2 * (x ^ 2 + y ^ 2) * y + μ * y) ^ 2 +
      (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x) ^ 2 - 2 * c * (x ^ 2 + y ^ 2) + (1 - μ) +
      2 * μ * (x ^ 2 + y ^ 2) / Real.sqrt (D x y)) :
    (∀ s ∈ leftEnergyComponent μ c,
      ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) s 0 = 0 ∧
        hamiltonianVectorField (leviCivitaHamiltonian μ c) s 1 = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * s 0) (t * s 1) ∧ 0 < W (t * s 0) (t * s 1)) ∧
    ∀ x y e₀ e₁ : ℝ, e₀ ^ 2 + e₁ ^ 2 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * x) (t * y) ∧ 0 < W (t * x) (t * y)) →
      (![x, y, 2 * (x ^ 2 + y ^ 2) * y + μ * y + Real.sqrt (W x y) * e₀,
        -(2 * (x ^ 2 + y ^ 2) * x) + μ * x + Real.sqrt (W x y) * e₁] : Phase) ∈
        leftEnergyComponent μ c :=
  left_component_velocity_fibre_aux μ c hμ0 hμ1 hc D W hD hW

end

namespace BirkhoffGlobalSection

/-- The selected component over its Hill region. For a position `(x, y)` let
`A = (2 (x² + y²) y + μ y, -2 (x² + y²) x + μ x)`, and let
`W (x, y) = |A|² - 2 c (x² + y²) + (1 - μ) + 2 μ (x² + y²) / √D` with the squared second collision
distance `D`; on the zero level, `W` is the squared speed of the position. If a point of the selected
component is not at rest, then `D > 0` and `W > 0` on the whole segment from the origin to its position.
Conversely, if `D > 0` and `W > 0` on the segment from the origin to `(x, y)`, then
`(x, y, A + √W e)` lies on the selected component for every unit vector `e`. -/
theorem left_component_velocity_fibre (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (D W : ℝ → ℝ → ℝ)
    (hD : ∀ x y, D x y = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2)
    (hW : ∀ x y, W x y = (2 * (x ^ 2 + y ^ 2) * y + μ * y) ^ 2 +
      (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x) ^ 2 - 2 * c * (x ^ 2 + y ^ 2) + (1 - μ) +
      2 * μ * (x ^ 2 + y ^ 2) / Real.sqrt (D x y)) :
    (∀ s ∈ leftEnergyComponent μ c,
      ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) s 0 = 0 ∧
        hamiltonianVectorField (leviCivitaHamiltonian μ c) s 1 = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * s 0) (t * s 1) ∧ 0 < W (t * s 0) (t * s 1)) ∧
    ∀ x y e₀ e₁ : ℝ, e₀ ^ 2 + e₁ ^ 2 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D (t * x) (t * y) ∧ 0 < W (t * x) (t * y)) →
      (![x, y, 2 * (x ^ 2 + y ^ 2) * y + μ * y + Real.sqrt (W x y) * e₀,
        -(2 * (x ^ 2 + y ^ 2) * x) + μ * x + Real.sqrt (W x y) * e₁] : Phase) ∈
        leftEnergyComponent μ c := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc D W hD hW
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
