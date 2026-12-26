import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Theorems.Thm_FiniteEnergyPlane_exists_normalFrame_of_hasExpAsymptoticsEnd
import Theorems.Thm_FiniteEnergyPlane_exists_isGraphChart_lift_of_normalFrame

section




namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

private theorem exists_isGraphChart_lift_of_hasExpAsymptoticsEnd_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) := by
  obtain ⟨N, c, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_normalFrame_of_hasExpAsymptoticsEnd H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hΓ₀ hu₀ hemb₀.2 hend₀
  exact exists_isGraphChart_lift_of_normalFrame H hH e he.1 ρ Γ₀ hu₀.1 u₀ hu₀.2.1 hu₀.2.2.1 N h1 h2 c v
    h3 h4 h5 h6 h7 h8

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) :=
  exists_isGraphChart_lift_of_hasExpAsymptoticsEnd_aux H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hend₀

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A graph chart around an embedded punctured disk with exponentially convergent ends. Let
`S = H⁻¹(1) ⊂ V 1` be strictly star-shaped, `e` an embedded disk in `S` of radius `ρ` with nicely
elliptic point `z₀`, `J` a compatible complex structure on `ξ`, and `(Γ₀, u₀)` a punctured
`J̃`-holomorphic disk with boundary on `e(B_ρ)` (`IsDiskCurve`), at least one puncture, embedded on the
closed disk minus `Γ₀`. Assume that at every puncture `w ∈ Γ₀` the end of `u₀` in the cylindrical
coordinates `cylEndAt w` converges to the trivial cylinder over some periodic Reeb orbit with sign
`-1`, exponentially fast in `C^∞` (`HasExpAsymptoticsEnd`). Then there is a graph chart `Φ` of
some width `c` around `(Γ₀, u₀)` (`IsGraphChart H e ρ Γ₀ u₀ c Φ`). Moreover the fibres over real `b` on the unit circle
lift continuously to the parameter disk: `Φ (e^{2πit}, b) = e (g (t, b))` for `|b| < c`, with `g` continuous
and values in `B_ρ`. -/
theorem exists_isGraphChart_lift_of_hasExpAsymptoticsEnd (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hend₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
