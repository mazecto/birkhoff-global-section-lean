import Definitions.Def_FiniteEnergyPlane_GraphChart
import Theorems.Thm_FiniteEnergyPlane_memLp_cylWeight_rpow
import Theorems.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture

section




/-! # `L⁴` of the cylindrical measure from power bounds -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNM

private lemma exists_pos_le (s : Finset ℂ) (f : ℂ → ℝ) (hf : ∀ w ∈ s, 0 < f w) :
    ∃ b : ℝ, 0 < b ∧ ∀ w ∈ s, b ≤ f w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, hb, h⟩ := ih fun w hw => hf w (Finset.mem_insert_of_mem hw)
    refine ⟨min b (f a), lt_min hb (hf a (Finset.mem_insert_self _ _)), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h w hw)

private lemma cylWeight_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hw))

private lemma continuous_cylWeight (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight; fun_prop

private lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  show cylDiskMeasure Γ₀ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))ᶜ = 0
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' measurableSet_ball]
  refine measure_mono_null (t := (Γ₀ : Set ℂ)) ?_ (Γ₀.finite_toSet.measure_zero _)
  rintro z ⟨h1, h2⟩
  by_contra hz
  exact h1 ⟨h2, hz⟩

end KUNM

open KUNM in
private theorem memLp_cylDiskMeasure_of_rpow_bound_aux (Γ₀ : Finset ℂ) {F : Type} [NormedAddCommGroup F]
    (g : ℂ → F) (hg : ContinuousOn g (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)))
    (hb : ∀ w ∈ Γ₀, ∃ ε > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w‖ →
      ‖z - w‖ < ε → ‖g z‖ ≤ K * ‖z - w‖ ^ β) :
    MemLp g 4 (cylDiskMeasure Γ₀) := by
  -- near each puncture, a bound by a power of the weight
  have h1 : ∀ w ∈ Γ₀, ∃ ε : ℝ, 0 < ε ∧ ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < ‖z - w‖ →
      ‖z - w‖ < ε → ‖g z‖ ≤ K * cylWeight Γ₀ z ^ β ∧ cylWeight Γ₀ z ≤ 1 := by
    intro w hw
    obtain ⟨ε, hε, β, hβ, K, hK⟩ := hb w hw
    obtain ⟨ε', hε', K', hK', h⟩ := cylWeight_bounds_near_puncture Γ₀ w hw
    refine ⟨min (min ε ε') K'⁻¹, lt_min (lt_min hε hε') (inv_pos.2 hK'), β, hβ,
      max K 0 * K' ^ β, by positivity, fun z hz0 hz => ?_⟩
    have hz1 := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hz2 := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hz3 := hz.trans_le (min_le_right _ _)
    obtain ⟨-, h3, h4, -⟩ := h z hz0 hz2
    have hW0 : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
    refine ⟨(hK z hz0 hz1).trans ?_, h4.trans ?_⟩
    · have h5 : ‖z - w‖ ≤ K' * cylWeight Γ₀ z := by
        rwa [inv_mul_le_iff₀ hK'] at h3
      calc K * ‖z - w‖ ^ β ≤ max K 0 * (K' * cylWeight Γ₀ z) ^ β :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow hz0.le h5 hβ.le) (by positivity)
              (le_max_right _ _)
        _ = _ := by rw [Real.mul_rpow hK'.le hW0]; ring
    · calc K' * ‖z - w‖ ≤ K' * K'⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hK'.ne'
  choose! ε hε β hβ K hK0 hK using h1
  obtain ⟨b, hb0, hbβ⟩ := exists_pos_le Γ₀ β hβ
  set Kc := closedBall (0 : ℂ) 1 \ ⋃ w ∈ Γ₀, ball w (ε w) with hKc
  have hKcc : IsCompact Kc :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun w _ => isOpen_ball)
  have hKΓ : ∀ z ∈ Kc, z ∉ (Γ₀ : Set ℂ) := fun z hz hzΓ =>
    hz.2 (Set.mem_biUnion hzΓ (mem_ball_self (hε z hzΓ)))
  have hcw : ContinuousOn (fun z => ‖g z‖ / cylWeight Γ₀ z ^ b) Kc :=
    (hg.mono fun z hz => ⟨hz.1, hKΓ z hz⟩).norm.div
      ((continuous_cylWeight Γ₀).continuousOn.rpow_const fun z hz =>
        Or.inl (cylWeight_pos (hKΓ z hz)).ne')
      fun z hz => (Real.rpow_pos_of_pos (cylWeight_pos (hKΓ z hz)) _).ne'
  obtain ⟨M, hM⟩ := (hKcc.image_of_continuousOn hcw).bddAbove
  set A := |M| + ∑ w ∈ Γ₀, K w with hA
  have hsum : 0 ≤ ∑ w ∈ Γ₀, K w := Finset.sum_nonneg hK0
  have hΩ : MeasurableSet (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    measurableSet_ball.diff Γ₀.finite_toSet.measurableSet
  have hmeas : AEStronglyMeasurable g (cylDiskMeasure Γ₀) := by
    have := (hg.mono (Set.diff_subset_diff_left ball_subset_closedBall)).aestronglyMeasurable
      (μ := cylDiskMeasure Γ₀) hΩ
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem Γ₀)] at this
  refine ((memLp_cylWeight_rpow Γ₀ b hb0).const_mul A).mono' hmeas ?_
  filter_upwards [ae_mem Γ₀] with z hz
  have hw := cylWeight_pos hz.2
  have hwb := Real.rpow_pos_of_pos hw b
  by_cases hzw : ∃ w ∈ Γ₀, z ∈ ball w (ε w)
  · obtain ⟨w, hwΓ, hzw⟩ := hzw
    have hne : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; exact hz.2 hwΓ))
    obtain ⟨h1, h2⟩ := hK w hwΓ z hne (by simpa [dist_eq_norm] using hzw)
    calc ‖g z‖ ≤ K w * cylWeight Γ₀ z ^ β w := h1
      _ ≤ K w * cylWeight Γ₀ z ^ b := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hw h2 (hbβ w hwΓ)) (hK0 w hwΓ)
      _ ≤ A * cylWeight Γ₀ z ^ b := by
          refine mul_le_mul_of_nonneg_right ?_ hwb.le
          have := Finset.single_le_sum hK0 hwΓ
          linarith [abs_nonneg M]
  · have hzK : z ∈ Kc := by
      refine ⟨ball_subset_closedBall hz.1, ?_⟩
      simp only [Set.mem_iUnion]
      rintro ⟨w, hw, h⟩
      exact hzw ⟨w, hw, h⟩
    have h1 : ‖g z‖ / cylWeight Γ₀ z ^ b ≤ M := hM ⟨z, hzK, rfl⟩
    rw [div_le_iff₀ hwb] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hwb.le)
    linarith [le_abs_self M]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric

private theorem solution (Γ₀ : Finset ℂ) {F : Type} [NormedAddCommGroup F]
    (g : ℂ → F) (hg : ContinuousOn g (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)))
    (hb : ∀ w ∈ Γ₀, ∃ ε > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w‖ →
      ‖z - w‖ < ε → ‖g z‖ ≤ K * ‖z - w‖ ^ β) :
    MemLp g 4 (cylDiskMeasure Γ₀) :=
  memLp_cylDiskMeasure_of_rpow_bound_aux Γ₀ g hg hb

end

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- A function that is continuous on the closed unit disk minus the finite set `Γ₀` and is `O(|z - w|^β)`
for some `β > 0` near each `w ∈ Γ₀` is in `L⁴(cylDiskMeasure Γ₀)`. -/
theorem memLp_cylDiskMeasure_of_rpow_bound (Γ₀ : Finset ℂ) {F : Type} [NormedAddCommGroup F]
    (g : ℂ → F) (hg : ContinuousOn g (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)))
    (hb : ∀ w ∈ Γ₀, ∃ ε > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w‖ →
      ‖z - w‖ < ε → ‖g z‖ ≤ K * ‖z - w‖ ^ β) :
    MemLp g 4 (cylDiskMeasure Γ₀) := by
  first
  | exact _root_.solution Γ₀ g hg hb
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
