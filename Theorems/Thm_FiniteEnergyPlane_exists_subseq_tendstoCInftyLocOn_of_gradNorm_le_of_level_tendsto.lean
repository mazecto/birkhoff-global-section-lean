import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn_of_exhaustion
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn
import Theorems.Thm_FiniteEnergyPlane_exists_uniform_coordinate_bounds_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exhaustion of an open set by open sets with compact closure in it. -/
private theorem gc_exh (W : Set ℂ) (hW : IsOpen W) : ∃ A : ℕ → Set ℂ, (∀ N, IsOpen (A N)) ∧ Monotone A ∧ (⋃ N, A N) = W ∧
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

private theorem exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      |aCoord (Hs k) (v k z)| ≤ M ∧ gradNorm (Hs k) (v k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧ JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  have hdiff : ∀ k, ∀ z ∈ U k, DifferentiableAt ℝ (v k) z := fun k z hz =>
    ((hv k).1.contDiffAt ((hU k).mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨φ, hφ, w, hw1, hw2, hw3, hw4⟩ := JHolomorphic.exists_subseq_tendstoCInftyLocOn_of_exhaustion
    (Jtilde H J) (fun k => Jtilde (Hs k) (Js k)) {y : V n | y ≠ 0} (jtilde_isAlmostComplexOn H hH J hJ).1
    (fun k => (jtilde_isAlmostComplexOn _ (hHs k) _ (hJs k)).1)
    (tendstoCInftyLocOn_jtilde_of_level_tendsto H hH Hs hHs hconv J hJ Js hJs hJconv) W hW U hU hUW v (fun k => (hv k).1)
    (fun k => (hv k).2.2.1) (fun K hK hKc => by
      obtain ⟨M, hM⟩ := hbd K hK hKc
      obtain ⟨K', h1, h2, B, hB, h3⟩ := exists_uniform_coordinate_bounds_of_level_tendsto H hH Hs hHs hconv M
      refine ⟨K', h1, h2, B * M, ?_⟩
      filter_upwards [hM, h3, hUW K hK hKc] with k e1 e2 e3 z hz
      have hne := (hv k).2.1 z (e3 hz)
      exact ⟨e2.1 _ hne (e1 z hz).1, (e2.2 _ z (hdiff k z (e3 hz)) hne (e1 z hz).1).trans
        (mul_le_mul_of_nonneg_left (e1 z hz).2 hB)⟩)
  have hφt := hφ.tendsto_atTop
  have hEw : energy H W w ≤ ENNReal.ofReal C := by
    obtain ⟨A, hA1, hA2, hA3, hA4⟩ := gc_exh W hW
    refine iSup₂_le fun ψ hψ => ?_
    have hlim : Tendsto (fun N : ℕ => ∫⁻ z in A N, ENNReal.ofReal (energyDensity H ψ w z)) atTop
        (𝓝 (∫⁻ z in W, ENNReal.ofReal (energyDensity H ψ w z))) := by
      have h := tendsto_measure_iUnion_atTop
        (μ := volume.withDensity fun z => ENNReal.ofReal (energyDensity H ψ w z)) hA2
      rw [hA3, withDensity_apply _ hW.measurableSet] at h
      refine h.congr fun N => ?_
      simp only [Function.comp_apply, withDensity_apply _ (hA1 N).measurableSet]
    refine le_of_tendsto' hlim fun N => ?_
    obtain ⟨K, hK1, hK2, hK3⟩ := hA4 N
    have hAW : A N ⊆ W := hK2.trans hK3
    have hev := hφt.eventually (hUW K hK3 hK1)
    refine (lintegral_energyDensity_le_liminf_of_level_tendsto H hH (fun k => Hs (φ k)) (fun k => hHs _)
      (fun K hK hKc m u hu => hφt.eventually (hconv K hK hKc m u hu)) (A N) (hA1 N) (fun k => v (φ k)) w ?_
      ((hw1.of_le (by simp)).mono hAW) (fun z hz => hw3 (hAW hz)) (fun z hz => ?_) ψ (hψ.1.of_le (by simp))).trans
      (liminf_le_of_frequently_le (Eventually.frequently ?_))
    · filter_upwards [hev] with k hk
      exact ⟨((hv _).1.of_le (by simp)).mono (hK2.trans hk), fun z hz => (hv _).2.1 z (hk (hK2 hz))⟩
    · exact JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn hW _ _ hw1 hw4 atTop id tendsto_id (fun _ => z) z (hAW hz)
        tendsto_const_nhds
    · filter_upwards [hev] with k hk
      calc ∫⁻ z in A N, ENNReal.ofReal (energyDensity (Hs (φ k)) ψ (v (φ k)) z)
          ≤ ∫⁻ z in U (φ k), ENNReal.ofReal (energyDensity (Hs (φ k)) ψ (v (φ k)) z) :=
            lintegral_mono_set (hK2.trans hk)
        _ ≤ energy (Hs (φ k)) (U (φ k)) (v (φ k)) :=
            le_iSup₂ (f := fun (ψ : ℝ → ℝ) (_ : Admissible ψ) =>
              ∫⁻ z in U (φ k), ENNReal.ofReal (energyDensity (Hs (φ k)) ψ (v (φ k)) z)) ψ hψ
        _ ≤ ENNReal.ofReal C := hE _
  exact ⟨φ, hφ, w, ⟨hw1, fun z hz => hw3 hz, hw2, lt_of_le_of_lt hEw ENNReal.ofReal_lt_top⟩, hEw, hw4⟩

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
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      |aCoord (Hs k) (v k z)| ≤ M ∧ gradNorm (Hs k) (v k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧ JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W :=
  exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv W hW U hU hUW v hv C hE hbd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness under gradient bounds for converging contact forms (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures. Let `W` be open and let `U k` be open sets such that every
compact subset of `W` lies in `U k` for large `k`. Let `v k` be finite-energy curves for `(Hs k, Js k)` on `U k` of energy at most
`C` whose coordinate `a` and gradient are bounded on compact subsets of `W`, for large `k`. Then a subsequence converges in
`C^∞_loc(W)` to a finite-energy curve for `(H, J)` on `W` of energy at most `C`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      |aCoord (Hs k) (v k z)| ≤ M ∧ gradNorm (Hs k) (v k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧ JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv W hW U hU hUW v hv C hE hbd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
