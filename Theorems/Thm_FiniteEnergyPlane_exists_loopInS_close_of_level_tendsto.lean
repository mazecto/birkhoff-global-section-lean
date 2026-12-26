import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_proj_aCoord_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_aCoord_exp_smul
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane

namespace FiniteEnergyPlane

private theorem exists_loopInS_close_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (P : ReebOrbit H)
    (W : Set ℂ) (hW : IsOpen W) (u : ℕ → ℂ → V n) (hu : ∀ k, ContDiffOn ℝ ∞ (u k) W)
    (hu0 : ∀ k, ∀ z ∈ W, u k z ≠ 0) (w : ℂ → V n) (hw : ContDiffOn ℝ ∞ w W)
    (hw0 : ∀ z ∈ W, w z ≠ 0) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∈ W) (ε : ℝ)
    (hclose : ∃ᶠ k in atTop, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) γ t - P.x (P.T * t + d)‖ ≤ ε) :
    ∃ d : ℝ, ∀ t : ℝ, ‖loopInS H w γ t - P.x (P.T * t + d)‖ ≤ ε := by
  obtain ⟨hpc, -⟩ := tendstoCInftyLocOn_proj_aCoord_of_level_tendsto H hH Hs hHs hconv
  have hne : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hv0 : ∀ k, ∀ z ∈ W, c k • u k z ≠ 0 := fun k z hz => smul_ne_zero (hc k).ne' (hu0 k z hz)
  have hcomp := tendstoCInftyLocOn_comp (X := ℂ) (Y := V n) (Z := V n) hW hne
    (fun k z => c k • u k z) w (fun k => proj (Hs k)) (proj H)
    (fun k => (contDiff_const_smul (c k)).comp_contDiffOn (hu k)) hw
    (fun k y hy => (contDiffAt_aCoord_proj (Hs k) (hHs k) y hy).2.contDiffWithinAt)
    (fun y hy => (contDiffAt_aCoord_proj H hH y hy).2.contDiffWithinAt) hv0 hw0 hvw hpc
  have hpt : ∀ t, Tendsto (fun k => loopInS (Hs k) (u k) γ t) atTop (𝓝 (loopInS H w γ t)) := by
    intro t
    have h0 := (hcomp {γ t} (Set.singleton_subset_iff.2 (hγ t)) isCompact_singleton 0).tendsto_at
      (Set.mem_singleton _)
    have h1 := (continuousMultilinearCurryFin0 ℝ ℂ (V n)).continuous.tendsto _ |>.comp h0
    have h2 : Tendsto (fun k => proj (Hs k) (c k • u k (γ t))) atTop (𝓝 (proj H (w (γ t)))) := by
      simpa [Function.comp_def] using h1
    refine h2.congr fun k => ?_
    have h3 := (proj_aCoord_exp_smul (Hs k) (hHs k) (Real.log (c k) / 2) (u k (γ t))
      (hu0 k _ (hγ t))).1
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log (hc k)] at h3
    exact h3
  obtain ⟨φ, hφ, hd⟩ := extraction_of_frequently_atTop hclose
  choose d hd using hd
  -- normalize the phases
  have hnorm : ∀ j, ∃ d' ∈ Set.Icc 0 P.T, ∀ t, P.x (P.T * t + d') = P.x (P.T * t + d j) := by
    intro j
    refine ⟨toIcoMod P.T_pos 0 (d j), ?_, fun t => ?_⟩
    · have := toIcoMod_mem_Ico P.T_pos 0 (d j)
      rw [zero_add] at this
      exact Set.Ico_subset_Icc_self this
    · have hp : Function.Periodic P.x P.T := P.periodic
      rw [toIcoMod, ← add_sub_assoc]
      exact hp.sub_zsmul_eq _
  choose d' hd' hdd using hnorm
  obtain ⟨d₀, -, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hd'
  refine ⟨d₀, fun t => ?_⟩
  have hx := (ReebOrbit.contDiff_x H hH P).continuous
  have h1 : Tendsto (fun j => P.x (P.T * t + d' (ψ j))) atTop (𝓝 (P.x (P.T * t + d₀))) :=
    (hx.tendsto _).comp (hlim.const_add _)
  have h2 := (hpt t).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  refine le_of_tendsto (h2.sub h1).norm (Eventually.of_forall fun j => ?_)
  have := hd (ψ j) t
  rw [← hdd] at this
  exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (P : ReebOrbit H)
    (W : Set ℂ) (hW : IsOpen W) (u : ℕ → ℂ → V n) (hu : ∀ k, ContDiffOn ℝ ∞ (u k) W)
    (hu0 : ∀ k, ∀ z ∈ W, u k z ≠ 0) (w : ℂ → V n) (hw : ContDiffOn ℝ ∞ w W)
    (hw0 : ∀ z ∈ W, w z ≠ 0) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∈ W) (ε : ℝ)
    (hclose : ∃ᶠ k in atTop, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) γ t - P.x (P.T * t + d)‖ ≤ ε) :
    ∃ d : ℝ, ∀ t : ℝ, ‖loopInS H w γ t - P.x (P.T * t + d)‖ ≤ ε :=
  exists_loopInS_close_of_level_tendsto_aux H hH Hs hHs hconv P W hW u hu hu0 w hw hw0 c hc hvw γ hγ ε hclose

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Closeness to a Reeb orbit passes to limits along converging levels. Let `Hs k → H` in
`C^∞_loc`, with strictly star-shaped levels, and let the rescaled maps `c k • u k` converge in
`C^∞_loc(W)` to `w`, all maps being smooth and nowhere zero. Let `P = (x, T)` be a periodic Reeb orbit
of `H` and `γ` a path in `W`. If for infinitely many `k` the path `proj ∘ u k ∘ γ` is uniformly
`ε`-close to some phase shift `x(T · + d)`, where `d` may depend on `k`, then so is `proj ∘ w ∘ γ`. -/
theorem exists_loopInS_close_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (P : ReebOrbit H)
    (W : Set ℂ) (hW : IsOpen W) (u : ℕ → ℂ → V n) (hu : ∀ k, ContDiffOn ℝ ∞ (u k) W)
    (hu0 : ∀ k, ∀ z ∈ W, u k z ≠ 0) (w : ℂ → V n) (hw : ContDiffOn ℝ ∞ w W)
    (hw0 : ∀ z ∈ W, w z ≠ 0) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w W)
    (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∈ W) (ε : ℝ)
    (hclose : ∃ᶠ k in atTop, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) γ t - P.x (P.T * t + d)‖ ≤ ε) :
    ∃ d : ℝ, ∀ t : ℝ, ‖loopInS H w γ t - P.x (P.T * t + d)‖ ≤ ε := by
  first
  | exact _root_.solution H hH Hs hHs hconv P W hW u hu hu0 w hw hw0 c hc hvw γ hγ ε hclose
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
