import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory MeasureTheory.Measure Set Metric Filter Function
open scoped Topology
set_option autoImplicit false

theorem MeasureTheory.integral_polar_sphere_centered {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Integrable f) :
    (∫ y, f y) = ∫ t : Ioi (0 : ℝ),
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (x + t.1 • ω.1) ∂volume.toSphere ∂Measure.volumeIoiPow (n - 1) := by sorry
