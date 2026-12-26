import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib

section




/-! Strictly increasing lift of an injective loop of winding number one on the unit circle. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem exists_strictMono_lift_of_hasLoopWind_one_aux (γ : ℝ → ℂ) (hγ : HasLoopWind γ 1)
    (h1 : ∀ t, ‖γ t‖ = 1) (hinj : InjOn γ (Ico 0 1)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, γ t = ccwLoop 1 (θ t) := by
  obtain ⟨hc, hper, -, θ, hθc, hθ, hθ1⟩ := hγ
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp : ∀ t, γ t = Complex.exp ((θ t : ℂ) * Complex.I) := fun t => by
    have := hθ t; rw [h1 t] at this; simpa using this
  have hint : ∀ s t, γ s = γ t → ∃ n : ℤ, θ s = θ t + n * (2 * Real.pi) := by
    intro s t h
    rw [hexp, hexp, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  -- the increment over one period is constant
  have hstep : ∀ t, θ (t + 1) = θ t + 2 * Real.pi := by
    set k : ℝ → ℝ := fun t => (θ (t + 1) - θ t) / (2 * Real.pi) with hk
    have hkc : Continuous k := ((hθc.comp (continuous_id.add continuous_const)).sub hθc).div_const _
    have hkZ : ∀ t, k t ∈ range ((↑) : ℤ → ℝ) := fun t => by
      obtain ⟨n, hn⟩ := hint (t + 1) t (hper t)
      exact ⟨n, by simp only [hk, hn]; field_simp; ring⟩
    have hk0 : k 0 = 1 := by
      simp only [hk, zero_add]; rw [hθ1]; push_cast; field_simp
    intro t
    have hkt : k t = k 0 := by
      by_contra hne
      choose n hn using hkZ
      have hcn : Continuous n := by
        have : Continuous (fun t => (n t : ℝ)) := by simpa only [hn] using hkc
        exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 this
      exact hne (by rw [← hn t, ← hn 0, PreconnectedSpace.constant inferInstance hcn])
    rw [hk0] at hkt
    simp only [hk] at hkt
    rw [div_eq_one_iff_eq hpi.ne'] at hkt
    linarith
  have hstepn : ∀ (n : ℤ) t, θ (t + n) = θ t + n * (2 * Real.pi) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have := hstep (t + n)
      have h2 := ih t
      push_cast at h2 ⊢
      rw [← add_assoc, this, h2]; ring
    | pred n ih =>
      intro t
      have := hstep (t + (-(n : ℝ) - 1))
      have h2 := ih t
      push_cast at h2 ⊢
      rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, h2] at this
      linarith
  have hpern : ∀ (n : ℤ) t, γ (t + n) = γ t := fun n t => by
    simpa using (hper.int_mul n) t
  have hθinj : Function.Injective θ := by
    intro s t hst
    have h : γ s = γ t := by rw [hexp, hexp, hst]
    have h' : γ (Int.fract s) = γ (Int.fract t) := by
      have e1 := hpern ⌊s⌋ (Int.fract s)
      have e2 := hpern ⌊t⌋ (Int.fract t)
      rw [Int.fract_add_floor] at e1 e2
      rw [← e1, ← e2, h]
    have hf := hinj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h'
    have hs : s = t + ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.fract_add_floor s, Int.fract_add_floor t]
    have := hstepn (⌊s⌋ - ⌊t⌋) t
    rw [← hs, hst] at this
    have h0 : ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) = 0 := by
      have : ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hpi.ne'
    rw [h0, add_zero] at hs; exact hs
  have hmono : StrictMono θ := by
    rcases hθc.strictMono_of_inj hθinj with h | h
    · exact h
    · have := h (zero_lt_one (α := ℝ))
      have h2 := hstep 0
      rw [zero_add] at h2
      linarith
  refine ⟨fun t => θ t / (2 * Real.pi), hθc.div_const _,
    fun s t h => div_lt_div_of_pos_right (hmono h) hpi, fun t => ?_, fun t => ?_⟩
  · simp only [hstep t]; field_simp
  · rw [hexp, ccwLoop]
    have : 2 * Real.pi * (θ t / (2 * Real.pi)) = θ t := by field_simp
    rw [this]; simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (γ : ℝ → ℂ) (hγ : HasLoopWind γ 1)
    (h1 : ∀ t, ‖γ t‖ = 1) (hinj : InjOn γ (Ico 0 1)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, γ t = ccwLoop 1 (θ t) :=
  exists_strictMono_lift_of_hasLoopWind_one_aux γ hγ h1 hinj

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- An injective loop of winding number one on the unit circle has a strictly increasing lift. Let `γ` be a
`1`-periodic loop in `ℂ` with `‖γ t‖ = 1`, winding number `1`, and injective on `[0, 1)`. Then
`γ(t) = e^{2πiθ(t)}` for a continuous strictly increasing `θ : ℝ → ℝ` with `θ(t + 1) = θ(t) + 1`. -/
theorem exists_strictMono_lift_of_hasLoopWind_one (γ : ℝ → ℂ) (hγ : HasLoopWind γ 1)
    (h1 : ∀ t, ‖γ t‖ = 1) (hinj : InjOn γ (Ico 0 1)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, γ t = ccwLoop 1 (θ t) := by
  first
  | exact _root_.solution γ hγ h1 hinj
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
