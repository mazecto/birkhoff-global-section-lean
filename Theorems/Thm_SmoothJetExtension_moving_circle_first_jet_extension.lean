import Mathlib
import Definitions.Def_BirkhoffGlobalSection_SphereContact
open BirkhoffGlobalSection Set Function
open scoped ContDiff

theorem SmoothJetExtension.moving_circle_first_jet_extension
    (k : ℝ × Plane → Phase) (hk : ContDiff ℝ ∞ k)
    (hinj : InjOn ((fun p : ℝ × Plane => (p.1, k p))) (Set.Icc (0 : ℝ) 1 ×ˢ unitCircle))
    (hreg : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ unitCircle), fderiv ℝ k p (0, circleTangent p.2) ≠ 0)
    (h : ℝ × Plane → ℝ) (hh : ContDiff ℝ ∞ h)
    (L : ℝ × Plane → ((ℝ × Phase) →L[ℝ] ℝ))
    (P : Set (ℝ × Plane)) (hPo : IsOpen P) (hAP : (Set.Icc (0 : ℝ) 1 ×ˢ unitCircle) ⊆ P)
    (hL : ContDiffOn ℝ ∞ L P)
    (hcomp : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ unitCircle), ∀ a b : ℝ,
      fderiv ℝ h p (a, b • circleTangent p.2) =
        L p (a, fderiv ℝ k p (a, b • circleTangent p.2))) :
    ∃ H : ℝ × Phase → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ unitCircle), H ((fun p : ℝ × Plane => (p.1, k p)) p) = h p ∧ fderiv ℝ H ((fun p : ℝ × Plane => (p.1, k p)) p) = L p := by sorry
