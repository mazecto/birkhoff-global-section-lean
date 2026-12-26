import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_zero_of_forall_ne_ray

section




namespace FiniteEnergyPlane

private theorem hasLoopWind_of_re_conj_mul_pos_aux {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k)
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (hpos : ∀ t, 0 < (starRingEnd ℂ (g t) * f t).re) : HasLoopWind f k := by
  obtain ⟨hgc, hgp, hg0, -⟩ := id hg
  set q : ℝ → ℂ := fun t => f t / g t with hq
  have hqc : Continuous q := hf.div hgc hg0
  have hqp : Function.Periodic q 1 := fun t => by simp only [hq, hper t, hgp t]
  have hqre : ∀ t, 0 < (q t).re := by
    intro t
    have hgt := hg0 t
    have hc : starRingEnd ℂ (g t) ≠ 0 := by simpa using hgt
    have : q t = (starRingEnd ℂ (g t) * f t) / ((Complex.normSq (g t) : ℝ) : ℂ) := by
      simp only [hq]
      rw [Complex.normSq_eq_conj_mul_self]
      field_simp
    rw [this, Complex.div_ofReal_re]
    exact div_pos (hpos t) (Complex.normSq_pos.2 hgt)
  have hq0 : HasLoopWind q 0 := by
    refine hasLoopWind_zero_of_forall_ne_ray q hqc hqp (-1) (by norm_num) fun t s hs h => ?_
    have := hqre t
    rw [h] at this
    simp at this
    linarith
  have hm := hasLoopWind_mul hg hq0
  rw [add_zero] at hm
  have hfe : (fun t => g t * q t) = f := by
    funext t; simp only [hq]; field_simp [hg0 t]
  rwa [hfe] at hm

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k)
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (hpos : ∀ t, 0 < (starRingEnd ℂ (g t) * f t).re) : HasLoopWind f k :=
  FiniteEnergyPlane.hasLoopWind_of_re_conj_mul_pos_aux hg hf hper hpos

end

namespace FiniteEnergyPlane

/-- Let `g` be a loop in `ℂ \ {0}` with winding number `k`, and `f` a continuous `1`-periodic loop
with `Re(conj (g t) · f t) > 0` for all `t` (so `f(t)` lies in the open half-plane on the side of
`g(t)`). Then `f` also has winding number `k`. -/
theorem hasLoopWind_of_re_conj_mul_pos {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k)
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (hpos : ∀ t, 0 < (starRingEnd ℂ (g t) * f t).re) : HasLoopWind f k := by
  first
  | exact _root_.solution hg hf hper hpos
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
