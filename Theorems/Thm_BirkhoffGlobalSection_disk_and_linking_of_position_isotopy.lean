import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace BirkhoffGlobalSection

open Set
open scoped ContDiff

/-- Knot invariants along an isotopy of simple position curves. Let `Γ` be a smooth family of
`1`-periodic loops on the selected component of the Levi-Civita energy level. Suppose that every position
curve `(z₁, z₂)` is simple, and that its velocity is a positive multiple of the nonzero position velocity
of the Hamiltonian field at the same point. Use the coordinates `(q₁, p₁, q₂, p₂) = (w₁, z₁, w₂, z₂)`,
and suppose that the loops `Γ 0` and `Γ 1` are positively transverse to `ker λ₀`. If the radial projection
of `Γ 0` bounds a smoothly embedded closed disk in the unit sphere, then so does that of `Γ 1`. If `Γ 0`
has linking number `m` with its small push-offs along `Q₂`, then so does `Γ 1`. -/
theorem disk_and_linking_of_position_isotopy (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (m : ℤ) (Γ : ℝ → ℝ → Phase)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hmem : ∀ τ s, Γ τ s ∈ leftEnergyComponent μ c)
    (hinj : ∀ τ s t, Γ τ s 0 = Γ τ t 0 → Γ τ s 1 = Γ τ t 1 → ∃ n : ℤ, s = t + n)
    (hv : ∀ τ s, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1 = 0))
    (hd : ∀ τ s, ∃ a : ℝ, 0 < a ∧
      deriv (Γ τ) s 0 = a * hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 ∧
      deriv (Γ τ) s 1 = a * hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1)
    (γ : ℝ → ℝ → HryniewiczCriterion.R4)
    (hγ : ∀ τ s, γ τ s = ![Γ τ s 2, Γ τ s 0, Γ τ s 3, Γ τ s 1])
    (hl0 : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (γ 0 s) (deriv (γ 0) s))
    (hl1 : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (γ 1 s) (deriv (γ 1) s))
    (hdisk : ∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
        (fun s => HryniewiczCriterion.radialNormalize
          (γ 0 s + ε • HryniewiczCriterion.quatQ2 (γ 0 s))) m) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle =
        range fun s => HryniewiczCriterion.radialNormalize (γ 1 s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 1 s))
        (fun s => HryniewiczCriterion.radialNormalize
          (γ 1 s + ε • HryniewiczCriterion.quatQ2 (γ 1 s))) m := by sorry

end BirkhoffGlobalSection
