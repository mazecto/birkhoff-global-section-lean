import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FredholmBanach_isMeagre_setOf_exists_zero_of_index_neg
import Theorems.Thm_FiniteEnergyPlane_exists_fredholm_cover_puncturedDisk
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_xiClose_forall_not_puncturedDisk_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ IsXiClose H k ε J J₀ ∧
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty → IsDiskCurve H J e z₀ (ball 0 ρ) Γ u →
        IsEmbeddedOnDisk Γ u → 0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        ¬ ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1) := by
  obtain ⟨Λ, _, _, _, _, J, δ, hδ, hcomp, hclose, E, Z, _, _, _, _, _, _, _, U, F, hU, hF, hreg,
    hcov⟩ := exists_fredholm_cover_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J₀ hJ₀
  set B : Set Λ := ⋃ i, {p : Λ | ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0} with hB
  have hBm : IsMeagre B := isMeagre_iUnion fun i =>
    FredholmBanach.isMeagre_setOf_exists_zero_of_index_neg (U i) (hU i) (F i) (hF i) (hreg i)
  obtain ⟨r, hr, hr'⟩ := hclose k ε hε
  have hd : Dense Bᶜ := dense_of_mem_residual hBm
  obtain ⟨p, hpB, hp⟩ := hd.exists_mem_open isOpen_ball
    ⟨0, mem_ball_self (lt_min hδ hr)⟩
  have hp' : ‖p‖ < min δ r := by simpa using hp
  refine ⟨J p, hcomp p (hp'.trans_le (min_le_left _ _)),
    hr' p (hp'.trans_le (min_le_right _ _)), ?_⟩
  intro Γ u hΓ hu hemb hpos hall
  obtain ⟨i, x, hx, hFx⟩ :=
    hcov p (hp'.trans_le (min_le_left _ _)) Γ u hΓ hu hemb hpos hall
  exact hpB (Set.mem_iUnion.2 ⟨i, x, hx, hFx⟩)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ IsXiClose H k ε J J₀ ∧
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty → IsDiskCurve H J e z₀ (ball 0 ρ) Γ u →
        IsEmbeddedOnDisk Γ u → 0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        ¬ ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1) :=
  exists_xiClose_forall_not_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J₀ hJ₀ k ε hε

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, Theorem 1.15; Hryniewicz (2014), Theorem 3.6. Let `e` embed
the disk of radius `ρ > 1` into `S` with exactly one characteristic zero `z₀` there, positive and nicely elliptic.
Suppose every periodic orbit of period at most `C` is nondegenerate of Conley–Zehnder index at least `3`.
Arbitrarily close in `C^k`, for every `k`, to every compatible `J₀` there is a compatible `J` for which there
is no embedded punctured `J̃`-holomorphic disk with boundary on `e`, winding once around `e z₀`, with
`∫ u*dλ > 0` and with a nonempty set of punctures, all negative and asymptotic to orbits of period
at most `C`. -/
theorem exists_xiClose_forall_not_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ IsXiClose H k ε J J₀ ∧
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty → IsDiskCurve H J e z₀ (ball 0 ρ) Γ u →
        IsEmbeddedOnDisk Γ u → 0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        ¬ ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J₀ hJ₀ k ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
