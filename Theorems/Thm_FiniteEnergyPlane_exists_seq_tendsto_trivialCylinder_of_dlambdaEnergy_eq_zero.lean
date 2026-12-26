import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_comp_mobius_eq_trivialCylinder_of_dlambdaEnergy_eq_zero
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocWithin_comp_of_eqOn
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_comp_mobius_of_compatible
import Theorems.Thm_FiniteEnergyPlane_mobius_disk_automorphism
import Mathlib.Analysis.Calculus.ContDiff.Operations

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ w : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (w n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (w n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin w (trivialCylinder P) (closedBall 0 1) {0} := by
  obtain ⟨a, α, ha, hΓ, hva⟩ := exists_comp_mobius_eq_trivialCylinder_of_dlambdaEnergy_eq_zero
    H hH J hJ P hP e z₀ he Γ v hv hends hzero
  set f : ℂ → ℂ := fun z => Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))
    with hfdef
  obtain ⟨hden, hinj, himg, -, -⟩ := mobius_disk_automorphism a ha α f fun _ => rfl
  have hf0 : f 0 = -(Complex.exp (α * Complex.I) * a) := by simp [hfdef]
  have hemb := fun n => isEmbeddedHoloDisk_comp_mobius_of_compatible H hH J hJ e z₀ (ball 0 1) (u n)
    (hu n) a ha α
  refine ⟨fun n z => u n (f z), fun n => (hemb n).1, fun n z hz => ?_, ?_⟩
  · exact hdis n (f z) (himg ▸ Set.mem_image_of_mem f hz)
  have hD : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hfs : ContDiffOn ℝ ∞ f (closedBall 0 1) := by
    have h1 : ContDiffOn ℂ ∞ (fun z : ℂ => z - a) (closedBall 0 1) :=
      (contDiff_id.sub contDiff_const).contDiffOn
    have h2 : ContDiffOn ℂ ∞ (fun z : ℂ => 1 - (starRingEnd ℂ) a * z) (closedBall 0 1) :=
      (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
    exact (contDiffOn_const.mul (h1.div h2 fun z hz => (hden z hz).1)).restrict_scalars ℝ
  refine tendstoCInftyLocWithin_comp_of_eqOn u v (trivialCylinder P) f (closedBall 0 1) Γ {0} hD
    Γ.finite_toSet.isClosed isClosed_singleton (fun n => ?_) hv.2.1 (hfs.mono Set.diff_subset) ?_ ?_
    hconv
  · exact (hu n).1.2.1.mono fun z hz => ⟨hz.1, by simp⟩
  · rintro z ⟨hz, hz0⟩
    refine ⟨himg ▸ Set.mem_image_of_mem f hz, fun hzΓ => hz0 ?_⟩
    rw [hΓ, ← hf0] at hzΓ
    exact hinj hz (by simp) hzΓ
  · rintro z ⟨hz, hz0⟩
    exact (hva z hz hz0).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ w : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (w n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (w n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin w (trivialCylinder P) (closedBall 0 1) {0} :=
  exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero_aux H hH J hJ P hP e z₀ he u hu hdis Γ v hv hconv hends hzero

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Lemmas 3.4 and 3.5; Hryniewicz (2014), Theorem 3.7.
Let `e` be a special spanning disk for the prime orbit `P`. Let `u n` be embedded `J̃`-holomorphic disks with
boundary loops in `e` of the open unit disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`, which
converge in `C^∞_loc` on the closed disk minus a finite set `Γ` to a punctured `J̃`-holomorphic disk `v` with
boundary loop in `e` of the closed disk winding once around `e z₀`. Suppose every point of `Γ` is a negative
nondegenerate puncture of `v` and `∫ v*dλ = 0`. Then there is a sequence of embedded `J̃`-holomorphic disks with
boundary loops in `e` of the open disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`, that converges
in `C^∞_loc` on the closed disk minus `0` to the trivial half-cylinder `trivialCylinder P` over `P`. -/
theorem exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ w : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (w n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (w n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin w (trivialCylinder P) (closedBall 0 1) {0} := by
  first
  | exact _root_.solution H hH J hJ P hP e z₀ he u hu hdis Γ v hv hconv hends hzero
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
