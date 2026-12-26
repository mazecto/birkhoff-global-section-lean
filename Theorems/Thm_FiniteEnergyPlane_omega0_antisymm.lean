import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib

section




namespace FiniteEnergyPlane

/-- The partner index `2i ↔ 2i+1`. -/
private def gbflxPairIdx {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

private theorem gbflxPairIdx_involutive {n : ℕ} : Function.Involutive (gbflxPairIdx (n := n)) := by
  intro k
  by_cases h : (k : ℕ) % 2 = 0
  · have h' : ¬ ((k : ℕ) + 1) % 2 = 0 := by omega
    simp only [gbflxPairIdx, h, h', dite_true, dite_false]
    ext; simp
  · have h' : ((k : ℕ) - 1) % 2 = 0 := by omega
    simp only [gbflxPairIdx, h, h', dite_true, dite_false]
    ext; simp; omega

private theorem gbflx_omega0_antisymm {n : ℕ} (u v : V n) : omega0 u v = -omega0 v u := by
  have e := Equiv.sum_comp (Function.Involutive.toPerm _ (gbflxPairIdx_involutive (n := n)))
    (fun k => j0 u k * v k)
  simp only [omega0, dot]
  rw [← e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.Involutive.coe_toPerm, gbflxPairIdx, j0]
  by_cases h : (k : ℕ) % 2 = 0
  · have h' : ¬ ((k : ℕ) + 1) % 2 = 0 := by omega
    simp only [h, h', if_true, if_false, dite_true, dite_false]
    have : (⟨(k : ℕ) + 1 - 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
      ext; simp
    rw [this]; ring
  · have h' : ((k : ℕ) - 1) % 2 = 0 := by omega
    simp only [h, h', if_true, if_false, dite_true, dite_false]
    have : (⟨(k : ℕ) - 1 + 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
      ext; simp; omega
    rw [this]; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {n : ℕ} (u v : V n) : omega0 u v = -omega0 v u :=
  gbflx_omega0_antisymm u v

end

namespace FiniteEnergyPlane

/-- The standard symplectic form `ω₀` on `V n = ℝ^{2n+2}` is antisymmetric. -/
theorem omega0_antisymm {n : ℕ} (u v : V n) : omega0 u v = -omega0 v u := by
  first
  | exact _root_.solution u v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
