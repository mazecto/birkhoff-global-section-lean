import Mathlib
import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Topology.CompactOpen

section

set_option autoImplicit false
open BirkhoffGlobalSection

private theorem solution {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hinv : IsAntipodallyInvariantComponent μ c)
    (hfree : IsAntipodallyFreeComponent μ c) :
    IsContinuousQuotientDynamics φ hanti := by
  letI : Setoid (LeftEnergyState μ c) := antipodalSetoid μ c
  refine ⟨?_, ?_, ?_⟩
  · have hq : Topology.IsQuotientMap
        (@Quotient.mk' (LeftEnergyState μ c) (antipodalSetoid μ c)) :=
      isQuotientMap_quotient_mk'
    apply hq.continuous_lift_prod_right
    change Continuous (fun p : ℝ × LeftEnergyState μ c =>
      (Quotient.mk' (φ p.1 p.2) : AntipodalQuotientState μ c))
    exact continuous_quotient_mk'.comp (φ.continuous continuous_fst continuous_snd)
  · intro x
    induction x using Quotient.inductionOn with
    | h s =>
      change (Quotient.mk' (φ 0 s) : AntipodalQuotientState μ c) = Quotient.mk' s
      rw [Flow.map_zero_apply]
  · intro t₁ t₂ x
    induction x using Quotient.inductionOn with
    | h s =>
      change (Quotient.mk' (φ (t₁ + t₂) s) : AntipodalQuotientState μ c) =
        Quotient.mk' (φ t₁ (φ t₂ s))
      rw [Flow.map_add]
#print axioms solution

end

namespace BirkhoffGlobalSection

/-- A continuous antipodally equivariant flow descends to a jointly continuous
real action on the free invariant antipodal quotient. -/
theorem antipodal_quotient_dynamics_continuous {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hinv : IsAntipodallyInvariantComponent μ c)
    (hfree : IsAntipodallyFreeComponent μ c) :
    IsContinuousQuotientDynamics φ hanti := by
  first
  | exact _root_.solution φ hanti hinv hfree
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
