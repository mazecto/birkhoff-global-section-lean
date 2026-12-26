import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Theorems.Thm_HryniewiczCriterion_exists_circle_param_of_image_eq
import Theorems.Thm_HryniewiczCriterion_disk_conormal_xi_winding_eq_one
import Theorems.Thm_HryniewiczCriterion_disk_conormal_pushOff_linking_zero
import Theorems.Thm_HryniewiczCriterion_selfLinking_eq_sub_of_pushOff_winding
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

section


open HryniewiczCriterion

private theorem solution (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime)
    (hD : BoundsDiskLikeGlobalSection H P) :
    IsUnknotted H P ∧ HasSelfLinkingNumber H P (-1) := by
  obtain ⟨e, he, hDS, hbd, htr, -⟩ := hD
  refine ⟨⟨e, he, hDS, hbd⟩, ?_⟩
  obtain ⟨u, hu, huper, hucirc, heu⟩ := exists_circle_param_of_image_eq H hS P e he hbd
  obtain ⟨r, θ, hr, hθ, hr0, hrper, hθper, hV⟩ :=
    disk_conormal_xi_winding_eq_one H hS P hP e he hDS hbd htr u hu huper hucirc heu
  obtain ⟨ε₀, hε₀, hl⟩ :=
    disk_conormal_pushOff_linking_zero H hS P hP e he hDS hbd u hu huper hucirc heu
  have key := selfLinking_eq_sub_of_pushOff_winding H hS P hP r θ hr hθ hr0 hrper 1
    (fun s => by rw [hθper s]; push_cast; ring) 0
    ⟨ε₀, hε₀, fun ε h1 h2 => by simpa only [hV] using hl ε h1 h2⟩
  simpa using key

end

namespace HryniewiczCriterion

/-- Hryniewicz, Theorem 1.7, "only if" direction: a prime periodic orbit of a
dynamically convex flow that bounds a disk-like global surface of section is unknotted
and has self-linking number `-1`. -/
theorem unknotted_selfLinking_of_bounds_global_section (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (hdc : IsDynamicallyConvex H)
    (P : PeriodicOrbit H) (hP : P.IsPrime)
    (hD : BoundsDiskLikeGlobalSection H P) :
    IsUnknotted H P ∧ HasSelfLinkingNumber H P (-1) := by
  first
  | exact _root_.solution H hS hdc P hP hD
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
