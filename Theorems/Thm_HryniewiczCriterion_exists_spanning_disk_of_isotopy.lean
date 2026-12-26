import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- Isotopic knots in the three-sphere bound disks together. Let `Γ` be a smooth family of `1`-periodic
loops in `ℝ⁴ \ {0}` which, for `τ ∈ [0, 1]`, are embedded and immersed after radial projection to the unit
sphere. If the radial projection of `Γ 0` bounds a smoothly embedded closed disk in the sphere, then so
does the radial projection of `Γ 1`. -/
theorem exists_spanning_disk_of_isotopy (Γ : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s])
    (e₀ : Plane → R4) (he₀ : IsSmoothDiskEmbedding e₀) (hs₀ : ∀ u, euclidNorm (e₀ u) = 1)
    (hb₀ : e₀ '' unitCircle = range fun s => radialNormalize (Γ 0 s)) :
    ∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (Γ 1 s) := by sorry

end HryniewiczCriterion
