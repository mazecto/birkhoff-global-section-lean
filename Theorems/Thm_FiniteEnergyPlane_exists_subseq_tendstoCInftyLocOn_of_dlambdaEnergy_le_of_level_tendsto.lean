import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_exists_bubble_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf_of_level_tendsto
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn
import Theorems.Thm_JHolomorphic_eventually_bounded_of_fderiv_bounded

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exhaustion of an open set by open sets with compact closure in it. -/
private theorem sg_exh (W : Set ℂ) (hW : IsOpen W) : ∃ A : ℕ → Set ℂ, (∀ N, IsOpen (A N)) ∧ Monotone A ∧ (⋃ N, A N) = W ∧
    ∀ N, ∃ K, IsCompact K ∧ A N ⊆ K ∧ K ⊆ W := by
  classical
  set c : ℕ → ℂ := fun N => TopologicalSpace.denseSeq ℂ N.unpair.1 with hc
  set r : ℕ → ℝ := fun N => 1 / ((N.unpair.2 : ℝ) + 1) with hrdef
  have hcov : ∀ z ∈ W, ∃ N, z ∈ ball (c N) (r N) ∧ closedBall (c N) (r N) ⊆ W := by
    intro z hz
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    refine ⟨Nat.pair i n, ?_, fun y hy => hεW ?_⟩
    · simpa [hc, hrdef, mem_ball] using hi
    · simp only [hc, hrdef, Nat.unpair_pair, mem_closedBall] at hy
      rw [mem_ball]
      calc dist y z ≤ dist y (TopologicalSpace.denseSeq ℂ i) + dist z (TopologicalSpace.denseSeq ℂ i) :=
            dist_triangle_right _ _ _
        _ < ε := by linarith
  refine ⟨fun N => ⋃ i ∈ {i ∈ Finset.range N | closedBall (c i) (r i) ⊆ W}, ball (c i) (r i),
    fun N => isOpen_biUnion fun _ _ => isOpen_ball, fun a b hab => ?_, ?_, fun N =>
    ⟨⋃ i ∈ {i ∈ Finset.range N | closedBall (c i) (r i) ⊆ W}, closedBall (c i) (r i), ?_, ?_, ?_⟩⟩
  · intro z hz
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop] at hz ⊢
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := hz
    exact ⟨i, ⟨h1.trans_le hab, h2⟩, h3⟩
  · ext z
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨N, i, ⟨-, h2⟩, h3⟩
      exact h2 (ball_subset_closedBall h3)
    · intro hz
      obtain ⟨i, h1, h2⟩ := hcov z hz
      exact ⟨i + 1, i, ⟨Nat.lt_succ_self i, h2⟩, h1⟩
  · exact Finset.isCompact_biUnion _ fun i _ => isCompact_closedBall _ _
  · exact Set.iUnion₂_mono fun i _ => ball_subset_closedBall
  · intro z hz
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop] at hz
    obtain ⟨i, ⟨-, h2⟩, h3⟩ := hz
    exact h2 h3

private theorem exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C e : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (he : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (hd : ∀ᶠ k in atTop, dlambdaEnergy (Hs k) (U k) (v k) ≤ ENNReal.ofReal e)
    (z₀ : ℂ) (hz₀ : z₀ ∈ W) (A : ℝ) (ha : ∀ᶠ k in atTop, |aCoord (Hs k) (v k z₀)| ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧
      dlambdaEnergy H W w ≤ liminf (fun j => dlambdaEnergy (Hs (φ j)) (U (φ j)) (v (φ j))) atTop ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  -- gradient bounds
  have hgrad : ∀ K ⊆ W, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, gradNorm (Hs k) (v k) z ≤ M := by
    intro K hK hKc
    by_contra hcon
    push_neg at hcon
    obtain ⟨ρ₀, hρ₀, hthick⟩ := hKc.exists_cthickening_subset_open hW hK
    have hev := (hUW _ hthick hKc.cthickening).and hd
    have hfr : ∀ j : ℕ, ∃ᶠ k in atTop, (∃ z ∈ K, (j : ℝ) < gradNorm (Hs k) (v k) z) ∧
        cthickening ρ₀ K ⊆ U k ∧ dlambdaEnergy (Hs k) (U k) (v k) ≤ ENNReal.ofReal e := fun j =>
      (hcon j).and_eventually hev |>.mono fun k hk => by simpa [and_assoc] using hk
    obtain ⟨ψ, hψ, hψP⟩ := extraction_forall_of_frequently hfr
    have hψt := hψ.tendsto_atTop
    choose hz h1 h2 using hψP
    choose z hzK hzg using hz
    obtain ⟨θ, hθ, z', r, Q, -, -, -, hsub, hQC, hlim⟩ := exists_bubble_of_level_tendsto H hH (fun k => Hs (ψ k))
      (fun _ => hHs _) (fun K hK hKc m u hu => hψt.eventually (hconv K hK hKc m u hu)) J hJ (fun k => Js (ψ k)) (fun _ => hJs _)
      (fun K hK hKc m u hu => hψt.eventually (hJconv K hK hKc m u hu)) (fun j => U (ψ j)) (fun _ => hU _)
      (fun k => v (ψ k)) (fun k => hv _) C (fun k => hE _) z ρ₀ hρ₀
      (fun j => (closedBall_subset_cthickening (hzK j) ρ₀).trans (h1 j))
      (tendsto_atTop_mono (fun j => (hzg j).le) tendsto_natCast_atTop_atTop)
    have hle : ENNReal.ofReal Q.T ≤ ENNReal.ofReal e := hlim.trans
      (limsup_le_of_le (h := Eventually.of_forall fun j => (lintegral_mono_set (hsub j)).trans (h2 _)))
    exact absurd ((ENNReal.ofReal_lt_ofReal_iff Q.T_pos).2 (he Q hQC)) (not_lt.2 hle)
  -- bounds of the coordinate
  have habd := JHolomorphic.eventually_bounded_of_fderiv_bounded W hW hWc (fun k z => aCoord (Hs k) (v k z)) z₀ hz₀
    ⟨A, ha⟩ (fun K hK hKc => by
      obtain ⟨M, hM⟩ := hgrad K hK hKc
      refine ⟨M, ?_⟩
      filter_upwards [hM, hUW K hK hKc] with k h1 h2 z hz
      have hdv : DifferentiableAt ℝ (v k) z :=
        ((hv k).1.contDiffAt ((hU k).mem_nhds (h2 hz))).differentiableAt (by simp)
      exact ⟨DifferentiableAt.comp (g := aCoord (Hs k)) (f := v k) z
        ((contDiffAt_aCoord_proj _ (hHs k) _ ((hv k).2.1 z (h2 hz))).1.differentiableAt (by simp)) hdv,
        (le_add_of_nonneg_right (norm_nonneg _)).trans (h1 z hz)⟩)
  obtain ⟨φ, hφ, w, hw, hEw, hwc⟩ := exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto H hH Hs hHs hconv
    J hJ Js hJs hJconv W hW U hU hUW v hv C hE (fun K hK hKc => by
      obtain ⟨M, hM⟩ := hgrad K hK hKc
      obtain ⟨B, hB⟩ := habd K hK hKc
      refine ⟨max B M, ?_⟩
      filter_upwards [hM, hB] with k h1 h2 z hz
      exact ⟨(h2 z hz).trans (le_max_left _ _), (h1 z hz).trans (le_max_right _ _)⟩)
  refine ⟨φ, hφ, w, hw, hEw, ?_, hwc⟩
  -- lower semicontinuity of the `dλ`-energy
  have hφt := hφ.tendsto_atTop
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := sg_exh W hW
  have hd1 : ∀ (H : V n → ℝ) (u : ℂ → V n) z, energyDensity H (fun _ => (1 : ℝ)) u z = dlambdaDensity H u z := by
    intro H u z
    simp [energyDensity, dlambdaDensity]
  have hlim : Tendsto (fun N : ℕ => dlambdaEnergy H (S N) w) atTop (𝓝 (dlambdaEnergy H W w)) := by
    have h := tendsto_measure_iUnion_atTop
      (μ := volume.withDensity fun z => ENNReal.ofReal (dlambdaDensity H w z)) hS2
    rw [hS3, withDensity_apply _ hW.measurableSet] at h
    refine h.congr fun N => ?_
    simp only [Function.comp_apply, withDensity_apply _ (hS1 N).measurableSet]
    rfl
  refine le_of_tendsto' hlim fun N => ?_
  obtain ⟨K, hK1, hK2, hK3⟩ := hS4 N
  have hSW : S N ⊆ W := hK2.trans hK3
  have hev := hφt.eventually (hUW K hK3 hK1)
  have h1 := lintegral_energyDensity_le_liminf_of_level_tendsto H hH (fun k => Hs (φ k)) (fun k => hHs _)
    (fun K hK hKc m u hu => hφt.eventually (hconv K hK hKc m u hu)) (S N) (hS1 N) (fun k => v (φ k)) w
    (by
      filter_upwards [hev] with k hk
      exact ⟨((hv _).1.of_le (by simp)).mono (hK2.trans hk), fun z hz => (hv _).2.1 z (hk (hK2 hz))⟩)
    ((hw.1.of_le (by simp)).mono hSW) (fun z hz => hw.2.1 z (hSW hz))
    (fun z hz => JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hW _ _ hw.1 hwc atTop id tendsto_id (fun _ => z) z (hSW hz)
      tendsto_const_nhds) (fun _ => 1) contDiff_const
  simp only [hd1] at h1
  refine h1.trans (liminf_le_liminf ?_)
  filter_upwards [hev] with k hk
  exact lintegral_mono_set (hK2.trans hk)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C e : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (he : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (hd : ∀ᶠ k in atTop, dlambdaEnergy (Hs k) (U k) (v k) ≤ ENNReal.ofReal e)
    (z₀ : ℂ) (hz₀ : z₀ ∈ W) (A : ℝ) (ha : ∀ᶠ k in atTop, |aCoord (Hs k) (v k z₀)| ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧
      dlambdaEnergy H W w ≤ liminf (fun j => dlambdaEnergy (Hs (φ j)) (U (φ j)) (v (φ j))) atTop ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W :=
  exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv W hW hWc U hU hUW v hv C e hE he hd z₀ hz₀ A ha

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness below the smallest period, for converging contact forms (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures. Let `W` be open and connected and let `U k` be open sets such
that every compact subset of `W` lies in `U k` for large `k`. Let `v k` be finite-energy curves for `(Hs k, Js k)` on `U k` of energy
at most `C`, and of `dλ`-energy at most `e` for large `k`, where `e` is smaller than every period at most `C` of `H`. If the
coordinate `a` of `v k` is bounded at some point of `W`, then a subsequence converges in `C^∞_loc(W)` to a finite-energy curve for
`(H, J)` on `W` of energy at most `C`, whose `dλ`-energy is at most the lower limit of those of the `v (φ j)`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le_of_level_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C e : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (he : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (hd : ∀ᶠ k in atTop, dlambdaEnergy (Hs k) (U k) (v k) ≤ ENNReal.ofReal e)
    (z₀ : ℂ) (hz₀ : z₀ ∈ W) (A : ℝ) (ha : ∀ᶠ k in atTop, |aCoord (Hs k) (v k z₀)| ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧
      dlambdaEnergy H W w ≤ liminf (fun j => dlambdaEnergy (Hs (φ j)) (U (φ j)) (v (φ j))) atTop ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv W hW hWc U hU hUW v hv C e hE he hd z₀ hz₀ A ha
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
