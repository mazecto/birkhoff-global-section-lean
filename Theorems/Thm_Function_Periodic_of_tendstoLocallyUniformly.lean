import Mathlib

section


open Filter Topology Set
open scoped ContDiff NNReal
open scoped NNReal

namespace Function.Periodic

private theorem of_tendstoLocallyUniformly_aux {E : Type*} [MetricSpace E]
    {x : ℕ → ℝ → E} {y : ℝ → E} {T : ℕ → ℝ} {T₀ : ℝ} (hx : TendstoLocallyUniformly x y atTop)
    (hy : Continuous y) (hT : Tendsto T atTop (𝓝 T₀)) (hTpos : ∀ k, 0 < T k)
    (hper : ∀ k, Function.Periodic (x k) (T k)) :
    Function.Periodic y T₀ ∧ (T₀ = 0 → ∀ t, y t = y 0) := by
  have hj : ∀ (g : ℕ → ℝ) (t : ℝ), Tendsto g atTop (𝓝 t) →
      Tendsto (fun k => x k (g k)) atTop (𝓝 (y t)) := fun g t hg =>
    hx.tendsto_comp hy.continuousAt hg
  constructor
  · intro t
    have h1 := hj (fun k => t + T k) (t + T₀) (hT.const_add t)
    have h2 := hj (fun _ => t) t tendsto_const_nhds
    simp only [fun k => hper k t] at h1
    exact tendsto_nhds_unique h1 h2
  · intro h0 t
    subst h0
    have h2 := hj (fun _ => 0) 0 tendsto_const_nhds
    have h3 : Tendsto (fun k => (⌊t / T k⌋ : ℝ) * T k) atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hT
      have ha := Int.floor_le (t / T k)
      have hb := Int.lt_floor_add_one (t / T k)
      have hp := hTpos k
      rw [le_div_iff₀ hp] at ha
      rw [div_lt_iff₀ hp] at hb
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    have h1 := hj _ t h3
    have h4 : ∀ k, x k ((⌊t / T k⌋ : ℝ) * T k) = x k 0 := fun k => by
      simpa using (hper k).int_mul ⌊t / T k⌋ 0
    simp only [h4] at h1
    exact tendsto_nhds_unique h1 h2

end Function.Periodic

open Function Function.Periodic

private theorem solution {E : Type*} [MetricSpace E]
    {x : ℕ → ℝ → E} {y : ℝ → E} {T : ℕ → ℝ} {T₀ : ℝ} (hx : TendstoLocallyUniformly x y atTop)
    (hy : Continuous y) (hT : Tendsto T atTop (𝓝 T₀)) (hTpos : ∀ k, 0 < T k)
    (hper : ∀ k, Function.Periodic (x k) (T k)) :
    Function.Periodic y T₀ ∧ (T₀ = 0 → ∀ t, y t = y 0) :=
  of_tendstoLocallyUniformly_aux hx hy hT hTpos hper

end

open Filter Topology Set
open scoped ContDiff NNReal

namespace Function.Periodic

/-- A continuous locally uniform limit of `T k`-periodic functions with `0 < T k → T₀` is `T₀`-periodic, and
it is constant if `T₀ = 0`. -/
theorem of_tendstoLocallyUniformly {E : Type*} [MetricSpace E]
    {x : ℕ → ℝ → E} {y : ℝ → E} {T : ℕ → ℝ} {T₀ : ℝ} (hx : TendstoLocallyUniformly x y atTop)
    (hy : Continuous y) (hT : Tendsto T atTop (𝓝 T₀)) (hTpos : ∀ k, 0 < T k)
    (hper : ∀ k, Function.Periodic (x k) (T k)) :
    Function.Periodic y T₀ ∧ (T₀ = 0 → ∀ t, y t = y 0) := by
  first
  | exact _root_.solution hx hy hT hTpos hper
  | (apply _root_.solution <;> assumption)

end Function.Periodic
