import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace BirkhoffGlobalSection

open Set

/-- Knot type of a symmetric retrograde orbit. Let `γ` be a trajectory of the regularized field on the
selected component with `γ (t + 2 T) = -γ t` and `γ (-t) = -ρ (γ t)`, where `ρ` is the reflection, and
suppose that its position never vanishes and never rests. Suppose also that on `[0, T]` the physical
position `2 z²` moves strictly to the right, and that it lies strictly below the axis on `(0, T)`. In the
coordinates `(q₁, p₁, q₂, p₂) = (w₁, z₁, w₂, z₂)`, the radial projection of the closed loop
`s ↦ γ (4 T s)` bounds a smoothly embedded closed disk in the unit sphere, and the loop has linking number
`-1` with its small push-offs along `Q₂`. -/
theorem disk_and_linking_of_symmetric_orbit (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (γ : ℝ → Phase) (T : ℝ) (hT : 0 < T)
    (hmem : ∀ t, γ t ∈ leftEnergyComponent μ c)
    (hγ : ∀ t, HasDerivAt γ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t)) t)
    (hanti : ∀ t, γ (t + 2 * T) = -γ t) (hrefl : ∀ t, γ (-t) = -jacobiQ₂Reflection (γ t))
    (hz : ∀ t, ¬ (γ t 0 = 0 ∧ γ t 1 = 0))
    (hrest : ∀ t, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 1 = 0))
    (hmono : StrictMonoOn (fun t => γ t 0 ^ 2 - γ t 1 ^ 2) (Icc 0 T))
    (hlow : ∀ t ∈ Ioo 0 T, γ t 0 * γ t 1 < 0) (g : ℝ → HryniewiczCriterion.R4)
    (hg : ∀ s, g s = ![γ (4 * T * s) 2, γ (4 * T * s) 0, γ (4 * T * s) 3, γ (4 * T * s) 1]) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (g s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (g s))
        (fun s => HryniewiczCriterion.radialNormalize
          (g s + ε • HryniewiczCriterion.quatQ2 (g s))) (-1) := by sorry

end BirkhoffGlobalSection
