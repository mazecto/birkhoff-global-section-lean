import Definitions.Def_FiniteEnergyPlane_SpanningDisk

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
  sorry

end FiniteEnergyPlane
