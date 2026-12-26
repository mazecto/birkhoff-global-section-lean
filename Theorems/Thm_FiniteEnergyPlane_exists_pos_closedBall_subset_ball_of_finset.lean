import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.Basic

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

private theorem midh2_core (Γ₀ : Finset ℂ) (h : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ z' ∈ Γ₀, closedBall z' (8 * r₂) ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → 8 * r₂ ≤ dist z' z'' := by
  have hloc : ∀ z' ∈ Γ₀, ∀ᶠ r in 𝓝 (0 : ℝ), closedBall z' (8 * r) ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → 8 * r ≤ dist z' z'' := by
    intro z' hz'
    have hW : IsOpen (ball (0 : ℂ) 1 ∩ ((Γ₀.erase z' : Finset ℂ) : Set ℂ)ᶜ) :=
      isOpen_ball.inter (Finset.isClosed _).isOpen_compl
    have hzW : z' ∈ ball (0 : ℂ) 1 ∩ ((Γ₀.erase z' : Finset ℂ) : Set ℂ)ᶜ :=
      ⟨h hz', by simp⟩
    obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.1 hW z' hzW
    have ht : Tendsto (fun r : ℝ => 8 * r) (𝓝 0) (𝓝 0) := by
      have := ((continuous_mul_left (8 : ℝ))).tendsto (0 : ℝ)
      simpa using this
    filter_upwards [ht.eventually (gt_mem_nhds hs)] with r hr
    refine ⟨fun w hw => (hsW (lt_of_le_of_lt (mem_closedBall.1 hw) hr)).1, fun z'' hz'' hne => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hmem : z'' ∈ ball z' s := by rw [mem_ball, dist_comm]; linarith
    have := (hsW hmem).2
    simp [hz'', hne] at this
  have hall := (Filter.eventually_all_finset Γ₀).2 hloc
  have hall' : ∀ᶠ r in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds hall
  obtain ⟨r, hr, hr0⟩ := (hall'.and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

private theorem exists_pos_closedBall_subset_ball_of_finset_aux (Γ₀ : Finset ℂ)
    (h : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Γ₀, closedBall z' r ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → r ≤ dist z' z'' := by
  obtain ⟨r₂, hr₂, hsep⟩ := midh2_core Γ₀ h
  exact ⟨8 * r₂, by positivity, hsep⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set

private theorem solution (Γ₀ : Finset ℂ)
    (h : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Γ₀, closedBall z' r ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → r ≤ dist z' z'' :=
  exists_pos_closedBall_subset_ball_of_finset_aux Γ₀ h

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- A finite set of points of the open unit disk admits a common radius `r > 0` such that the closed
disk of radius `r` about each point lies in the open unit disk and contains no other point of the
set. -/
theorem exists_pos_closedBall_subset_ball_of_finset (Γ₀ : Finset ℂ)
    (h : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Γ₀, closedBall z' r ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → r ≤ dist z' z'' := by
  first
  | exact _root_.solution Γ₀ h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
