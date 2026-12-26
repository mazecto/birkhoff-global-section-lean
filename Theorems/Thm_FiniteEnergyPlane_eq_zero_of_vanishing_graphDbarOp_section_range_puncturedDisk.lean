import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_isCROperator_graphDbarOp_section_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_eq_zero_of_vanishing_isCROperator_range_puncturedDisk

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem eq_zero_of_vanishing_graphDbarOp_section_range_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, v)) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 := by
  refine Exists.elim (exists_isCROperator_graphDbarOp_section_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ) fun σ h => ?_
  refine Exists.elim h fun E h => Exists.elim h fun B h => ?_
  exact eq_zero_of_vanishing_isCROperator_range_puncturedDisk Γ₀ σ E B h.1 _ h.2.1 ℓ hbd hrange W hW hWne
    hWs hvan

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, v)) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 :=
  eq_zero_of_vanishing_graphDbarOp_section_range_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ ℓ hbd hrange W hW hWne hWs hvan

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: unique continuation for the cokernel of the
partial derivative `L` at `(p₀, 0)`, in the section variable, of the graph Cauchy–Riemann operator.
Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
Let `ℓ` be a continuous linear functional on `cylW1p Γ₀` that is bounded in the `L⁴` norm of the first component
of the weighted 1-jet. If `ℓ` vanishes on the range of `L` and on the 1-jets of all smooth functions
supported in some nonempty open subset of the open punctured disk, then `ℓ = 0`. -/
theorem eq_zero_of_vanishing_graphDbarOp_section_range_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)) (0, v)) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ ℓ hbd hrange W hW hWne hWs hvan
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
