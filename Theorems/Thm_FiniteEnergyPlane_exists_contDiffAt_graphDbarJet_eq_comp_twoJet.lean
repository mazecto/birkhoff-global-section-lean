import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- The unweighted graph Cauchy–Riemann jet depends smoothly on the parameter, the 2-jet of the chart
and the jet of the section: for a family `(p, y) ↦ Jt p y` smooth on `Λ × (V 1 \ {0})` there is one
map `G`, smooth near every point with `y ≠ 0` and `A` bijective, such that for every chart `Φ` that is
`C²` near `(z, b)` with `Φ (z, b) ≠ 0` and `DΦ(z, b)` bijective,
`graphDbarJet Φ (Jt p) ∅ z b P Q = G (p, Φ (z, b), DΦ(z, b), D²Φ(z, b), P, Q)`. -/
theorem exists_contDiffAt_graphDbarJet_eq_comp_twoJet {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0})) :
    ∃ G : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
        (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) → ℂ × (ℂ [×1]→L[ℝ] ℂ),
      (∀ x : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
          (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ),
        x.2.1 ≠ 0 → Function.Bijective x.2.2.1 → ContDiffAt ℝ ∞ G x) ∧
      ∀ (Φ : ℂ × ℂ → V 1) (p : Λ) (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q : ℂ [×2]→L[ℝ] ℂ),
        ContDiffAt ℝ 2 Φ (z, b) → Φ (z, b) ≠ 0 → Function.Bijective (fderiv ℝ Φ (z, b)) →
        graphDbarJet Φ (Jt p) ∅ z b P Q =
          G (p, Φ (z, b), fderiv ℝ Φ (z, b), fderiv ℝ (fderiv ℝ Φ) (z, b), P, Q) := by
  sorry

end FiniteEnergyPlane
