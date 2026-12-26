import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Theorems.Thm_FiniteEnergyPlane_exists_expDecay_of_isAsymptoticallyCylindricalEnd
import Theorems.Thm_FiniteEnergyPlane_expDecayCInfty_of_tendstoZeroCInfty

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem hasExpAsymptoticsEnd_of_isAsymptoticallyCylindricalEnd_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hac : IsAsymptoticallyCylindricalEnd H u cylEnd P ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u cylEnd P ε b := by
  obtain ⟨d, c, ha, hw⟩ := hac
  obtain ⟨δ, hδ, C, s₀, hdec⟩ :=
    exists_expDecay_of_isAsymptoticallyCylindricalEnd H hH J hJ u hu P hP ε hε d c ha hw
  refine ⟨δ / 2, by positivity, d, c, ?_, ?_⟩
  · refine expDecayCInfty_of_tendstoZeroCInfty _ ha δ C s₀ (fun s hs t => ?_) (δ / 2) (by linarith)
    rw [Real.norm_eq_abs]
    exact (hdec s hs t).1
  · exact expDecayCInfty_of_tendstoZeroCInfty _ hw δ C s₀ (fun s hs t => (hdec s hs t).2)
      (δ / 2) (by linarith)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hac : IsAsymptoticallyCylindricalEnd H u cylEnd P ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u cylEnd P ε b :=
  hasExpAsymptoticsEnd_of_isAsymptoticallyCylindricalEnd_aux H hH J hJ u hu P hP ε hε hac

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic curve on `D \ {0}` that is asymptotically cylindrical over a
nondegenerate periodic Reeb orbit `P` at the puncture converges to the trivial cylinder over `P`
exponentially fast in `C^∞`, for some rate `b > 0`. In particular the puncture satisfies
Hryniewicz, Definition 2.9 (1), (2), (4). -/
theorem hasExpAsymptoticsEnd_of_isAsymptoticallyCylindricalEnd {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hac : IsAsymptoticallyCylindricalEnd H u cylEnd P ε) :
    ∃ b > 0, HasExpAsymptoticsEnd H u cylEnd P ε b := by
  first
  | exact _root_.solution H hH J hJ u hu P hP ε hε hac
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
