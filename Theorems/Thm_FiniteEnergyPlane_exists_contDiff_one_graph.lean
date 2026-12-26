import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- A curve `(y(t), x(t))` with `y` decreasing to `0` and `x/y → 0`, `x'/y' → 0` is a `C¹` graph over `[0, b)`. -/
private theorem exists_contDiff_one_graph_aux (x y x' y' : ℝ → ℝ) (T : ℝ) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hyc : Continuous y') (hxc : Continuous x')
    (hneg : ∀ t ≥ T, y' t < 0) (hpos : ∀ t ≥ T, 0 < y t) (hy0 : Tendsto y atTop (𝓝 0))
    (h1 : ∀ ε > 0, ∀ᶠ t in atTop, |x t| ≤ ε * y t)
    (h2 : ∀ ε > 0, ∀ᶠ t in atTop, |x' t / y' t| ≤ ε) :
    ∃ (S : ℝ → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ 1 S ∧ (∀ η ≤ 0, S η = 0 ∧ deriv S η = 0) ∧
      (∀ η ∈ Ioo 0 b, ∃ t > T, y t = η) ∧
      ∀ t > T, y t < b → S (y t) = x t ∧ deriv S (y t) = x' t / y' t := by
  classical
  have hycont : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hxcont : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hanti : StrictAntiOn y (Ici T) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici T) hycont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hy t).deriv]; exact hneg t (le_of_lt ht)
  set B := y T with hB
  have hB0 : 0 < B := hpos T le_rfl
  have hsurj : ∀ η, ∃ t, η ∈ Ioo 0 B → T < t ∧ y t = η := by
    intro η
    by_cases hη : η ∈ Ioo 0 B
    · obtain ⟨t₁, ht₁, ht₁T⟩ := ((hy0.eventually (gt_mem_nhds hη.1)).and (eventually_ge_atTop T)).exists
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' ht₁T hycont.continuousOn ⟨ht₁.le, hη.2.le⟩
      refine ⟨t, fun _ => ⟨lt_of_le_of_ne ht.1 ?_, hte⟩⟩
      rintro rfl
      exact hη.2.ne hte.symm
    · exact ⟨0, fun h => absurd h hη⟩
  choose τ hτ using hsurj
  have hτy : ∀ t > T, τ (y t) = t := by
    intro t ht
    have hm : y t ∈ Ioo 0 B := ⟨hpos t ht.le, hanti (self_mem_Ici) (show T ≤ t from ht.le) ht⟩
    have := hτ _ hm
    exact hanti.injOn (show T ≤ _ from this.1.le) (show T ≤ t from ht.le) this.2
  have hτanti : StrictMonoOn (fun η => -τ η) (Ioo 0 B) := by
    intro η hη ζ hζ hlt
    have a := hτ η hη
    have b := hτ ζ hζ
    by_contra hcon
    have h3 : τ η ≤ τ ζ := by simpa using hcon
    have := hanti.antitoneOn (show T ≤ _ from a.1.le) (show T ≤ _ from b.1.le) h3
    rw [a.2, b.2] at this
    linarith
  have hτc : ∀ η ∈ Ioo 0 B, ContinuousAt τ η := by
    intro η hη
    have h3 : ContinuousAt (fun η => -τ η) η := by
      refine hτanti.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hη.1 hη.2) ?_
      refine mem_of_superset (Iio_mem_nhds (show -τ η < -T by linarith [(hτ η hη).1])) fun t ht => ?_
      have ht' : T < -t := by have : t < -T := ht; linarith
      refine ⟨y (-t), ⟨hpos _ ht'.le, hanti self_mem_Ici (show T ≤ -t from ht'.le) ht'⟩, ?_⟩
      simp only [hτy _ ht', neg_neg]
    have h4 := h3.neg
    convert h4 using 1
    funext ζ; simp
  have hτd : ∀ η ∈ Ioo 0 B, HasDerivAt τ (y' (τ η))⁻¹ η := fun η hη =>
    (hy (τ η)).of_local_left_inverse (hτc η hη) (hneg _ (hτ η hη).1.le).ne
      (by filter_upwards [Ioo_mem_nhds hη.1 hη.2] with ζ hζ using (hτ ζ hζ).2)
  have hsd : ∀ η ∈ Ioo 0 B, HasDerivAt (fun η => x (τ η)) (x' (τ η) / y' (τ η)) η := fun η hη =>
    (hx (τ η)).comp η (hτd η hη)
  -- behaviour at `0`
  have hsmall : ∀ ε > 0, ∃ c > 0, c ≤ B ∧ ∀ η ∈ Ioo 0 c, |x (τ η)| ≤ ε * η ∧ |x' (τ η) / y' (τ η)| ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((h1 ε hε).and (h2 ε hε))
    set M' := max M T with hM'
    refine ⟨y M', hpos _ (le_max_right _ _), hanti.antitoneOn self_mem_Ici (show T ≤ M' from le_max_right _ _)
      (le_max_right _ _), fun η hη => ?_⟩
    have hηB : η ∈ Ioo 0 B := ⟨hη.1, hη.2.trans_le (hanti.antitoneOn self_mem_Ici
      (show T ≤ M' from le_max_right _ _) (le_max_right _ _))⟩
    have a := hτ η hηB
    have hle : M' ≤ τ η := by
      by_contra hcon
      have := hanti (show T ≤ _ from a.1.le) (show T ≤ M' from le_max_right _ _) (not_le.1 hcon)
      rw [a.2] at this
      linarith [hη.2]
    have := hM _ ((le_max_left _ _).trans hle)
    rwa [a.2] at this
  let β : ContDiffBump (0 : ℝ) := ⟨B / 4, B / 2, by positivity, by linarith⟩
  have hβs : ContDiff ℝ ∞ β := β.contDiff
  have hβd : ∀ η, HasDerivAt β (deriv β η) η := fun η => (hβs.differentiable (by simp) η).hasDerivAt
  have hβ1 : ∀ η, |η| < B / 4 → β =ᶠ[𝓝 η] fun _ => 1 := fun η hη => by
    filter_upwards [isOpen_ball.mem_nhds (show η ∈ ball (0 : ℝ) (B / 4) by simpa using hη)] with ζ hζ
    exact β.one_of_mem_closedBall (ball_subset_closedBall hζ)
  have hβ0 : ∀ η, B / 2 < η → β =ᶠ[𝓝 η] fun _ => 0 := fun η hη => by
    filter_upwards [lt_mem_nhds hη] with ζ hζ
    refine β.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    exact hζ.le.trans (le_abs_self _)
  set S : ℝ → ℝ := fun η => if 0 < η then β η * x (τ η) else 0 with hS
  set D : ℝ → ℝ := fun η => if 0 < η then deriv β η * x (τ η) + β η * (x' (τ η) / y' (τ η)) else 0 with hD
  have hDs : ∀ ε > 0, ∃ c > 0, ∀ η, |η| < c → |S η| ≤ ε * |η| ∧ |D η| ≤ ε := by
    intro ε hε
    obtain ⟨c, hc, hcB, h⟩ := hsmall ε hε
    refine ⟨min c (B / 4), by positivity, fun η hη => ?_⟩
    by_cases h0 : 0 < η
    · rw [abs_of_pos h0] at hη ⊢
      have a := h η ⟨h0, hη.trans_le (min_le_left _ _)⟩
      have b := hβ1 η (by rw [abs_of_pos h0]; exact hη.trans_le (min_le_right _ _))
      simp only [hS, hD, h0, if_true]
      rw [b.deriv_eq, b.eq_of_nhds]
      simpa using a
    · simp only [hS, hD, h0, if_false, abs_zero]
      exact ⟨by positivity, hε.le⟩
  have hSD : ∀ η, HasDerivAt S (D η) η := by
    intro η
    rcases lt_trichotomy η 0 with h0 | h0 | h0
    · have : S =ᶠ[𝓝 η] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h0] with ζ hζ
        exact if_neg (not_lt.2 (le_of_lt hζ))
      rw [show D η = 0 from if_neg (not_lt.2 h0.le)]
      exact (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq this
    · subst h0
      have hS0 : S 0 = 0 := if_neg (lt_irrefl _)
      rw [show D 0 = 0 from if_neg (lt_irrefl _), hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨c, hc, h⟩ := hDs ε hε
      filter_upwards [ball_mem_nhds (0 : ℝ) hc] with ζ hζ
      have := (h ζ (by simpa using hζ)).1
      simpa [hS0] using this
    · have hev : S =ᶠ[𝓝 η] fun η => β η * x (τ η) := by
        filter_upwards [lt_mem_nhds h0] with ζ hζ
        exact if_pos hζ
      by_cases hηB : η < B
      · rw [show D η = _ from if_pos h0]
        exact ((hβd η).mul (hsd η ⟨h0, hηB⟩)).congr_of_eventuallyEq hev
      · have b := hβ0 η (by linarith [not_lt.1 hηB])
        rw [show D η = _ from if_pos h0, b.deriv_eq, b.eq_of_nhds]
        simp only [deriv_const', zero_mul, add_zero]
        refine (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq (hev.trans ?_)
        filter_upwards [b] with ζ hζ
        rw [hζ, zero_mul]
  have hDc : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro η
    rcases lt_trichotomy η 0 with h0 | h0 | h0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h0] with ζ hζ
      exact (if_neg (not_lt.2 (le_of_lt hζ))).symm
    · subst h0
      have hD0 : D 0 = 0 := if_neg (lt_irrefl _)
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨c, hc, h⟩ := hDs (ε / 2) (half_pos hε)
      refine ⟨c, hc, fun {ζ} hζ => ?_⟩
      have := (h ζ (by simpa using hζ)).2
      rw [hD0, Real.dist_eq, sub_zero]
      linarith
    · have hev : (fun η => deriv β η * x (τ η) + β η * (x' (τ η) / y' (τ η))) =ᶠ[𝓝 η] D := by
        filter_upwards [lt_mem_nhds h0] with ζ hζ
        exact (if_pos hζ).symm
      by_cases hηB : η < B
      · refine ContinuousAt.congr ?_ hev
        have a := hτc η ⟨h0, hηB⟩
        have b : ContinuousAt (deriv β) η := (hβs.continuous_deriv (by simp)).continuousAt
        exact (b.mul (hxcont.continuousAt.comp a)).add (hβs.continuous.continuousAt.mul
          ((hxc.continuousAt.comp a).div (hyc.continuousAt.comp a) (hneg _ (hτ η ⟨h0, hηB⟩).1.le).ne))
      · refine (continuousAt_const (y := (0 : ℝ))).congr (EventuallyEq.trans ?_ hev)
        have b := hβ0 η (by linarith [not_lt.1 hηB])
        filter_upwards [b, b.deriv] with ζ h3 h4
        rw [h3, h4]; simp
  have hdS : deriv S = D := funext fun η => (hSD η).deriv
  refine ⟨S, B / 4, by positivity, contDiff_one_iff_deriv.2 ⟨fun η => (hSD η).differentiableAt, hdS ▸ hDc⟩,
    fun η hη => ⟨if_neg (not_lt.2 hη), by rw [hdS]; exact if_neg (not_lt.2 hη)⟩,
    fun η hη => ⟨τ η, hτ η ⟨hη.1, by linarith [hη.2]⟩⟩, fun t ht htb => ?_⟩
  have h0 := hpos t ht.le
  have b := hβ1 (y t) (by rwa [abs_of_pos h0])
  rw [hdS]
  simp only [hS, hD, h0, if_true]
  rw [b.deriv_eq, b.eq_of_nhds, hτy t ht]
  simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (x y x' y' : ℝ → ℝ) (T : ℝ) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hyc : Continuous y') (hxc : Continuous x')
    (hneg : ∀ t ≥ T, y' t < 0) (hpos : ∀ t ≥ T, 0 < y t) (hy0 : Tendsto y atTop (𝓝 0))
    (h1 : ∀ ε > 0, ∀ᶠ t in atTop, |x t| ≤ ε * y t)
    (h2 : ∀ ε > 0, ∀ᶠ t in atTop, |x' t / y' t| ≤ ε) :
    ∃ (S : ℝ → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ 1 S ∧ (∀ η ≤ 0, S η = 0 ∧ deriv S η = 0) ∧
      (∀ η ∈ Ioo 0 b, ∃ t > T, y t = η) ∧
      ∀ t > T, y t < b → S (y t) = x t ∧ deriv S (y t) = x' t / y' t :=
  exists_contDiff_one_graph_aux x y x' y' T hy hx hyc hxc hneg hpos hy0 h1 h2

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The end of a plane curve as a `C¹` graph. Let `x, y` be `C¹` functions on the line with `y > 0` and `y' < 0` for `t ≥ T`, `y → 0`,
`x / y → 0` and `x' / y' → 0` as `t → ∞`. There are `b > 0` and a `C¹` function `S` on the line that vanishes with its derivative on
`(-∞, 0]` such that every `η ∈ (0, b)` is `y t` for some `t > T`, and for `t > T` with `y t < b` one has `S (y t) = x t` and
`S' (y t) = x' t / y' t`. -/
theorem exists_contDiff_one_graph (x y x' y' : ℝ → ℝ) (T : ℝ) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hyc : Continuous y') (hxc : Continuous x')
    (hneg : ∀ t ≥ T, y' t < 0) (hpos : ∀ t ≥ T, 0 < y t) (hy0 : Tendsto y atTop (𝓝 0))
    (h1 : ∀ ε > 0, ∀ᶠ t in atTop, |x t| ≤ ε * y t)
    (h2 : ∀ ε > 0, ∀ᶠ t in atTop, |x' t / y' t| ≤ ε) :
    ∃ (S : ℝ → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ 1 S ∧ (∀ η ≤ 0, S η = 0 ∧ deriv S η = 0) ∧
      (∀ η ∈ Ioo 0 b, ∃ t > T, y t = η) ∧
      ∀ t > T, y t < b → S (y t) = x t ∧ deriv S (y t) = x' t / y' t := by
  first
  | exact _root_.solution x y x' y' T hy hx hyc hxc hneg hpos hy0 h1 h2
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
