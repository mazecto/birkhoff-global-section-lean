import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_imageCoordinate_of_isEmbeddedHoloDisk
import Theorems.Thm_FiniteEnergyPlane_exists_pos_eq_of_image_slice_eq
import Theorems.Thm_FiniteEnergyPlane_exists_slice_C1_close
import Theorems.Thm_FiniteEnergyPlane_eventually_C1_close_of_tendstoCInftyLocWithin
import Theorems.Thm_FiniteEnergyPlane_exists_pos_subset_image_of_injOn_Ioo

section




/-! Sketch of `eventually_image_eq_of_holoDisk_family` over five published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem eventually_image_eq_of_holoDisk_family_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → V 1)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z)
    (hΦhol : ∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z)))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (v : ℕ → ℂ → V 1) (hv : ∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k))
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) :
    ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
      v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 := by
  obtain ⟨δ, θ, hδ, hM1, hM2⟩ :=
    exists_imageCoordinate_of_isEmbeddedHoloDisk H hH J hJ e ρ he z₀ r hr hz₀ u hu
  have hinj : Set.InjOn (fun z => Φ (0, z)) (closedBall 0 1) := by
    intro z hz z' hz' h
    simp only at h
    rw [hΦ0 z hz, hΦ0 z' hz'] at h
    exact hu.2.1 (by simpa using hz) (by simpa using hz') h
  obtain ⟨δD, hδD, hδDε, hD⟩ := exists_pos_eq_of_image_slice_eq ε hε Φ hΦ hΦd hinj
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  obtain ⟨σ₀, hσ₀, hC0⟩ := exists_slice_C1_close ε Φ hΦ 0 h0 δ hδ
  have hfd0 : ∀ z ∈ closedBall (0 : ℂ) 1,
      fderivWithin ℝ (fun w => Φ (0, w)) (closedBall 0 1) z =
        fderivWithin ℝ u (closedBall 0 1) z :=
    fun z hz => fderivWithin_congr' (fun w hw => hΦ0 w hw) hz
  set a := min δD σ₀ with ha_def
  have ha : 0 < a := lt_min hδD hσ₀
  have haD : a ≤ δD := min_le_left _ _
  have haσ : a ≤ σ₀ := min_le_right _ _
  have hsub : ∀ τ ∈ Set.Ioo (-a) a, τ ∈ Set.Ioo (-ε) ε := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsubD : ∀ τ ∈ Set.Ioo (-a) a, τ ∈ Set.Ioo (-δD) δD := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclose : ∀ τ ∈ Set.Ioo (-a) a, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖(fun w => Φ (τ, w)) z - u z‖ ≤ δ ∧
        ‖fderivWithin ℝ (fun w => Φ (τ, w)) (closedBall 0 1) z -
          fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ := by
    intro τ hτ z hz
    have hτσ : |τ - 0| < σ₀ := by
      rw [sub_zero, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
    have := hC0 τ (hsub τ hτ) hτσ z hz
    rw [hΦ0 z hz, hfd0 z hz] at this
    exact this
  set f : ℝ → ℝ := fun τ => θ (fun z => Φ (τ, z)) with hf_def
  have hcont : ContinuousOn f (Set.Ioo (-a) a) := by
    rw [Metric.continuousOn_iff]
    intro τ₀ hτ₀ η hη
    obtain ⟨σ₁, hσ₁, h1⟩ := hM2 _ (hΦhol τ₀ (hsub τ₀ hτ₀)) (hclose τ₀ hτ₀) η hη
    obtain ⟨σ₂, hσ₂, h2⟩ := exists_slice_C1_close ε Φ hΦ τ₀ (hsub τ₀ hτ₀) σ₁ hσ₁
    refine ⟨σ₂, hσ₂, fun τ hτ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact h1 _ (hΦhol τ (hsub τ hτ)) (h2 τ (hsub τ hτ) hdist)
  have hinjf : Set.InjOn f (Set.Ioo (-a) a) := by
    intro τ hτ τ' hτ' h
    have himg := hM1 _ _ (hΦhol τ (hsub τ hτ)) (hΦhol τ' (hsub τ' hτ')) (hclose τ hτ)
      (hclose τ' hτ') h
    exact hD τ (hsubD τ hτ) τ' (hsubD τ' hτ') himg
  obtain ⟨η, hη, hI⟩ := exists_pos_subset_image_of_injOn_Ioo a ha f hcont hinjf
  have h0a : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
  obtain ⟨σ₃, hσ₃, h3⟩ := hM2 _ (hΦhol 0 h0) (hclose 0 h0a) η hη
  filter_upwards [eventually_C1_close_of_tendstoCInftyLocWithin v u hvu (min σ₃ δ)
    (lt_min hσ₃ hδ)] with k hk
  have hk3 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v k z - (fun w => Φ (0, w)) z‖ ≤ σ₃ ∧
      ‖fderivWithin ℝ (v k) (closedBall 0 1) z -
        fderivWithin ℝ (fun w => Φ (0, w)) (closedBall 0 1) z‖ ≤ σ₃ := by
    intro z hz
    obtain ⟨hk1, hk2⟩ := hk z hz
    refine ⟨?_, ?_⟩
    · simp only [hΦ0 z hz]; exact hk1.trans (min_le_left _ _)
    · rw [hfd0 z hz]; exact hk2.trans (min_le_left _ _)
  have hkδ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v k z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ (v k) (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ :=
    fun z hz => ⟨(hk z hz).1.trans (min_le_right _ _), (hk z hz).2.trans (min_le_right _ _)⟩
  obtain ⟨τ, hτ, hfτ⟩ := hI (θ (v k)) (h3 (v k) (hv k) hk3)
  exact ⟨τ, hsub τ hτ, hM1 _ _ (hv k) (hΦhol τ (hsub τ hτ)) hkδ (hclose τ hτ) hfτ.symm⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → V 1)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z)
    (hΦhol : ∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z)))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (v : ℕ → ℂ → V 1) (hv : ∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k))
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) :
    ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
      v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 :=
  eventually_image_eq_of_holoDisk_family_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu ε hε Φ hΦ hΦ0 hΦhol hΦd v hv hvu

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 18. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one
characteristic zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk
with boundary loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. Let `Φ` be any `C¹` family on
`(-ε, ε) × D` of such disks with `Φ(0, ·) = u` and injective derivative. If such disks `v_k` converge to `u`
in `C^∞` on the closed disk, then for all large `k` the image of `v_k` is the image of some `Φ(τ, ·)`. -/
theorem eventually_image_eq_of_holoDisk_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → V 1)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z)
    (hΦhol : ∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z)))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (v : ℕ → ℂ → V 1) (hv : ∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k))
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) :
    ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
      v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 := by
  first
  | exact _root_.solution H hH J hJ e ρ he z₀ r hr hz₀ u hu ε hε Φ hΦ hΦ0 hΦhol hΦd v hv hvu
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
