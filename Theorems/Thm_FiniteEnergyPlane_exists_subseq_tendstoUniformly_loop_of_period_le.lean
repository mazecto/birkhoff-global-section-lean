import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_period_lower_bound
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reeb
import Theorems.Thm_LipschitzOnWith_exists_limit_solution_of_tendstoUniformlyOn
import Theorems.Thm_Function_Periodic_of_tendstoLocallyUniformly

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_subseq_tendstoUniformly_loop_of_period_le_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (Q : ℕ → ReebOrbit H) (c : ℕ → ℝ) (C : ℝ) (hC : ∀ k, (Q k).T ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, Tendsto (fun j => (Q (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoUniformly (fun j t => (Q (φ j)).x ((Q (φ j)).T * t + c (φ j))) (fun t : ℝ => P.x (P.T * t)) atTop := by
  obtain ⟨T₀, hT₀, hTP⟩ := exists_period_lower_bound H hH
  have hS := isCompact_energySurface H hH
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_reeb H hH
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨⟨p, T⟩, hpT, φ, hφ, hlim⟩ := (hS.prod (isCompact_Icc (a := T₀) (b := C))).tendsto_subseq
    (x := fun k => ((Q k).x (c k), (Q k).T)) (fun k => ⟨(Q k).mem _, hTP _, hC k⟩)
  have hp : Tendsto (fun j => (Q (φ j)).x (0 + c (φ j))) atTop (𝓝 p) := by
    have h1 : Tendsto (fun j => (Q (φ j)).x (c (φ j))) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
    simpa only [zero_add] using h1
  have hT : Tendsto (fun j => (Q (φ j)).T) atTop (𝓝 T) := (continuous_snd.tendsto _).comp hlim
  have hTpos : 0 < T := hT₀.trans_le hpT.2.1
  obtain ⟨y, hy, hyS, -, hyu⟩ := LipschitzOnWith.exists_limit_solution_of_tendstoUniformlyOn
    (Xs := fun _ => reeb H) hK hS.isClosed
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε)
    (fun j t => (Q (φ j)).x (t + c (φ j))) (fun j t => ((Q (φ j)).hasDerivAt _).comp_add_const t _)
    (fun j t => (Q (φ j)).mem _) p hp
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hper := (Function.Periodic.of_tendstoLocallyUniformly hyu hyc hT (fun j => (Q (φ j)).T_pos) (fun j t => by
    show (Q (φ j)).x (t + (Q (φ j)).T + c (φ j)) = _
    rw [add_right_comm]; exact (Q (φ j)).periodic _)).1
  set P : ReebOrbit H := ⟨y, T, hTpos, hyS, hy, hper⟩
  have hLip : ∀ a b, ‖y a - y b‖ ≤ M * ‖a - b‖ := fun a b =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
      (fun t _ => (hy t).hasDerivWithinAt) (fun t _ => hM _ (hyS t)) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨φ, hφ, P, hT, ?_⟩
  have hon := (tendstoLocallyUniformly_iff_forall_isCompact.1 hyu) (Set.Icc 0 C) isCompact_Icc
  rw [Metric.tendstoUniformlyOn_iff] at hon
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsm : Tendsto (fun j => M * ‖T - (Q (φ j)).T‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => T - (Q (φ j)).T) atTop (𝓝 (T - T)) := tendsto_const_nhds.sub hT
    simpa using h1.norm.const_mul M
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hyS 0))
  filter_upwards [hon (ε / 2) (half_pos hε), hsm.eventually (gt_mem_nhds (half_pos hε))] with j h1 h2 t
  -- reduce to `t ∈ [0, 1)`
  have e1 : (Q (φ j)).x ((Q (φ j)).T * t + c (φ j)) = (Q (φ j)).x ((Q (φ j)).T * Int.fract t + c (φ j)) := by
    have hq : Function.Periodic (Q (φ j)).x (Q (φ j)).T := (Q (φ j)).periodic
    rw [← hq.sub_int_mul_eq ⌊t⌋, Int.fract]; congr 1; ring
  have e2 : y (T * t) = y (T * Int.fract t) := by
    rw [← hper.sub_int_mul_eq ⌊t⌋, Int.fract]; congr 1; ring
  show dist (y (T * t)) _ < ε
  rw [e1, e2]
  set s := Int.fract t
  have hs0 : 0 ≤ s := Int.fract_nonneg t
  have hs1 : s ≤ 1 := (Int.fract_lt_one t).le
  have hTj := (Q (φ j)).T_pos
  have h3 := h1 ((Q (φ j)).T * s) ⟨mul_nonneg hTj.le hs0, by nlinarith [hC (φ j)]⟩
  have h4 : dist (y (T * s)) (y ((Q (φ j)).T * s)) ≤ M * ‖T - (Q (φ j)).T‖ := by
    rw [dist_eq_norm]
    refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_right (norm_nonneg _) hs1
  linarith [dist_triangle (y (T * s)) (y ((Q (φ j)).T * s)) ((Q (φ j)).x ((Q (φ j)).T * s + c (φ j)))]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (Q : ℕ → ReebOrbit H) (c : ℕ → ℝ) (C : ℝ) (hC : ∀ k, (Q k).T ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, Tendsto (fun j => (Q (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoUniformly (fun j t => (Q (φ j)).x ((Q (φ j)).T * t + c (φ j))) (fun t : ℝ => P.x (P.T * t)) atTop :=
  exists_subseq_tendstoUniformly_loop_of_period_le_aux H hH Q c C hC

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness of parametrized periodic Reeb orbits of bounded period on a strictly star-shaped level: of the loops
`t ↦ (Q k).x ((Q k).T * t + c k)`, a subsequence converges uniformly to the loop of a periodic orbit whose period is the limit of the
periods. -/
theorem exists_subseq_tendstoUniformly_loop_of_period_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (Q : ℕ → ReebOrbit H) (c : ℕ → ℝ) (C : ℝ) (hC : ∀ k, (Q k).T ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, Tendsto (fun j => (Q (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoUniformly (fun j t => (Q (φ j)).x ((Q (φ j)).T * t + c (φ j))) (fun t : ℝ => P.x (P.T * t)) atTop := by
  first
  | exact _root_.solution H hH Q c C hC
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
