import Definitions.Def_JHolomorphic_Setting

section




namespace JHolomorphic

open Metric Filter Topology

/-- A `J`-holomorphic map stays `J`-holomorphic under a real rescaling and translation of the
domain: if `u` is `J`-holomorphic on `U ⊆ ℂ`, then `ζ ↦ u (a + c ζ)` (`a ∈ ℂ`, `c ∈ ℝ`) is
`J`-holomorphic on the preimage `{ζ | a + c ζ ∈ U}`. -/
private theorem isJHolomorphicOn_comp_affine_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (u : ℂ → E) (hu : IsJHolomorphicOn J U u)
    (a : ℂ) (c : ℝ) :
    IsJHolomorphicOn J {ζ | a + (c : ℂ) * ζ ∈ U} (fun ζ => u (a + (c : ℂ) * ζ)) := by
  intro ζ hζ
  obtain ⟨hd, hdb⟩ := hu _ hζ
  have hA : HasFDerivAt (fun ζ : ℂ => a + (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h1 : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
      have e : (fun ζ : ℂ => (c : ℂ) * ζ) = fun ζ => c • ζ := by
        funext w; simp [Complex.real_smul]
      rw [e]
      exact (hasFDerivAt_id ζ).const_smul c
    simpa using h1.const_add a
  have hcomp := hd.hasFDerivAt.comp ζ hA
  refine ⟨hcomp.differentiableAt, ?_⟩
  unfold dbarJ at hdb ⊢
  rw [show (fun ζ => u (a + (c : ℂ) * ζ)) = u ∘ (fun ζ => a + (c : ℂ) * ζ) from rfl,
    hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rw [Function.comp_apply, ← smul_add, hdb, smul_zero]

end JHolomorphic

open JHolomorphic

open Metric Filter Topology

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (u : ℂ → E) (hu : IsJHolomorphicOn J U u)
    (a : ℂ) (c : ℝ) :
    IsJHolomorphicOn J {ζ | a + (c : ℂ) * ζ ∈ U} (fun ζ => u (a + (c : ℂ) * ζ)) :=
  JHolomorphic.isJHolomorphicOn_comp_affine_aux J U u hu a c

end

namespace JHolomorphic

open Metric Filter Topology

/-- A `J`-holomorphic map stays `J`-holomorphic under a real rescaling and translation of the
domain: if `u` is `J`-holomorphic on `U ⊆ ℂ`, then `ζ ↦ u (a + c ζ)` (`a ∈ ℂ`, `c ∈ ℝ`) is
`J`-holomorphic on the preimage `{ζ | a + c ζ ∈ U}`. -/
theorem isJHolomorphicOn_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (u : ℂ → E) (hu : IsJHolomorphicOn J U u)
    (a : ℂ) (c : ℝ) :
    IsJHolomorphicOn J {ζ | a + (c : ℂ) * ζ ∈ U} (fun ζ => u (a + (c : ℂ) * ζ)) := by
  first
  | exact _root_.solution J U u hu a c
  | (apply _root_.solution <;> assumption)

end JHolomorphic
