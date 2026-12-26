import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJO

private lemma flow_all {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) : ∃ Φ : ℝ → V n → V n,
    ∀ y : ℝ → V n, (∀ s, y s ∈ energySurface H) → (∀ s, HasDerivAt y (reeb H (y s)) s) → ∀ s, y s = Φ s (y 0) := by
  obtain ⟨Φ, r1, r2, r3, -, -, r6⟩ := exists_reebFlow H hH
  refine ⟨Φ, fun y hy hd s => ?_⟩
  have key : ∀ s, HasDerivAt (fun s => Φ (-s) (y s)) 0 s := by
    intro s
    have hG := (r1.differentiable (by simp) (-s, y s)).hasFDerivAt
    have h1 := hG.comp_hasDerivAt s ((hasDerivAt_neg s).prodMk (hd s))
    have e1 := (hG.comp_hasDerivAt (-s) ((hasDerivAt_id' (-s)).prodMk (hasDerivAt_const (-s) (y s)))).unique (r6 (-s) (y s) (hy s)).1
    have e2 := (HasFDerivAt.comp (g := fun p : ℝ × V n => Φ p.1 p.2) (y s) hG (hasFDerivAt_prodMk_right (-s) (y s))).fderiv
    have e3 : fderiv ℝ (Φ (-s)) (y s) (reeb H (y s)) = fderiv ℝ (fun p : ℝ × V n => Φ p.1 p.2) (-s, y s) (0, reeb H (y s)) := by
      have e2' : fderiv ℝ (Φ (-s)) (y s) = _ := e2
      rw [e2']; simp
    rw [(r6 (-s) (y s) (hy s)).2.1] at e3
    have e4 : fderiv ℝ (fun p : ℝ × V n => Φ p.1 p.2) (-s, y s) (-1, reeb H (y s)) = 0 := by
      have : ((-1 : ℝ), reeb H (y s)) = -((1 : ℝ), (0 : V n)) + ((0 : ℝ), reeb H (y s)) := by simp
      rw [this, map_add, map_neg, e1, ← e3]; simp
    rw [e4] at h1
    exact h1
  have h := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt) (fun s => (key s).deriv) s 0
  simp only [neg_zero, r2] at h
  rw [← h, r3, add_neg_cancel, r2]

private theorem main {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (hP : P.IsPrime) (hPQ : Set.range Q.x = Set.range P.x) :
    P.T ≤ Q.T ∧ ∃ c : ℝ, ∀ τ : ℝ, Q.x τ = P.x (τ + c) := by
  obtain ⟨c, hc⟩ : Q.x 0 ∈ range P.x := hPQ ▸ mem_range_self 0
  have hs : ∀ τ, Q.x τ = P.x (τ + c) := by
    obtain ⟨Φ, b⟩ := flow_all H hH
    intro τ
    rw [b (fun τ => Q.x τ) Q.mem Q.hasDerivAt τ,
      b (fun τ => P.x (τ + c)) (fun τ => P.mem _) (fun τ => (P.hasDerivAt (τ + c)).comp_add_const τ c) τ]
    simp only [zero_add, hc]
  refine ⟨?_, c, hs⟩
  by_contra h
  push_neg at h
  refine hP Q.T Q.T_pos h ?_
  have h1 := hs (Q.T - c)
  have h2 := hs (-c)
  rw [sub_add_cancel] at h1
  rw [neg_add_cancel] at h2
  rw [← h1, ← h2, sub_eq_neg_add, Q.periodic]

end CJO

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (hP : P.IsPrime) (hPQ : Set.range Q.x = Set.range P.x) :
    P.T ≤ Q.T ∧ ∃ c : ℝ, ∀ τ : ℝ, Q.x τ = P.x (τ + c) :=
  CJO.main H hH P Q hP hPQ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Two periodic Reeb orbits with the same image differ by a time shift. If `P` is prime and `Q` is a periodic Reeb orbit with the
same image, then `P.T ≤ Q.T` and `Q.x τ = P.x (τ + c)` for some `c`. -/
theorem period_le_and_exists_shift_of_range_eq {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (hP : P.IsPrime) (hPQ : Set.range Q.x = Set.range P.x) :
    P.T ≤ Q.T ∧ ∃ c : ℝ, ∀ τ : ℝ, Q.x τ = P.x (τ + c) := by
  first
  | exact _root_.solution H hH P Q hP hPQ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
