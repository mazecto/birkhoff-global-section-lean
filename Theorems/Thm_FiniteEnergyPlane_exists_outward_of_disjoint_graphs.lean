import Mathlib

section




namespace FiniteEnergyPlane

open Metric Set Filter Topology

/-- heights of a family of graphs over a compact parameter interval are continuous -/
private lemma ncu_cont {P : Type*} [TopologicalSpace P] (C : P → ℝ → ℂ) (hC : Continuous fun q : P × ℝ => C q.1 q.2)
    (B : Set ℂ) (hCB : ∀ p s, C p s ∈ B) (Θ : ℂ → ℂ) (b : ℂ → ℝ) (hΘ : ContinuousOn Θ B)
    (hb : ContinuousOn b B) (β : P × sphere (0 : ℂ) 1 → ℝ)
    (hβ : ∀ p (θ : sphere (0 : ℂ) 1), ∃ s ∈ Icc (0 : ℝ) 1, Θ (C p s) = θ ∧ b (C p s) = β (p, θ))
    (hinj : ∀ p s s', Θ (C p s) = Θ (C p s') → C p s = C p s') : Continuous β := by
  refine continuous_iff_isClosed.2 fun A hA => ?_
  have h1 : β ⁻¹' A = Prod.fst '' {q : (P × sphere (0 : ℂ) 1) × Icc (0 : ℝ) 1 |
      Θ (C q.1.1 q.2) = q.1.2 ∧ b (C q.1.1 q.2) ∈ A} := by
    ext ⟨p, θ⟩
    simp only [mem_preimage, mem_image, mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨s, hs, h1, h2⟩ := hβ p θ
      exact ⟨((p, θ), ⟨s, hs⟩), ⟨h1, by rw [h2]; exact h⟩, rfl⟩
    · rintro ⟨⟨⟨p', θ'⟩, s⟩, ⟨h1, h2⟩, h3⟩
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨s', hs, h4, h5⟩ := hβ p' θ'
      rw [← h5, hinj p' s' s (h4.trans h1.symm)]; exact h2
  rw [h1]
  refine isClosedMap_fst_of_compactSpace _ ?_
  have hc : Continuous fun q : (P × sphere (0 : ℂ) 1) × Icc (0 : ℝ) 1 => C q.1.1 q.2 :=
    hC.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  exact (isClosed_eq (hΘ.comp_continuous hc fun _ => hCB _ _)
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).inter
    (hA.preimage (hb.comp_continuous hc fun _ => hCB _ _))

/-- A continuous one-parameter family of disjoint closed graphs over the circle moves strictly outwards on one side. -/
private theorem ncu_out (ε : ℝ) (hε : 0 < ε) (C : ℝ → ℝ → ℂ)
    (hC : ContinuousOn (fun q : ℝ × ℝ => C q.1 q.2) (Ioo (-ε) ε ×ˢ univ))
    (B : Set ℂ) (hCB : ∀ τ ∈ Ioo (-ε) ε, ∀ s, C τ s ∈ B) (Θ : ℂ → ℂ) (b : ℂ → ℝ) (hΘ : ContinuousOn Θ B)
    (hb : ContinuousOn b B) (hΘb : ∀ z ∈ B, ∀ z' ∈ B, Θ z = Θ z' → b z = b z' → z = z')
    (hsurj : ∀ τ ∈ Ioo (-ε) ε, ∀ θ : ℂ, ‖θ‖ = 1 → ∃ s ∈ Icc (0 : ℝ) 1, Θ (C τ s) = θ)
    (hinj : ∀ τ ∈ Ioo (-ε) ε, ∀ s s', Θ (C τ s) = Θ (C τ s') → C τ s = C τ s')
    (hdisj : ∀ τ ∈ Ioo (-ε) ε, ∀ τ' ∈ Ioo (-ε) ε, ∀ s s', C τ s = C τ' s' → τ = τ') :
    ∃ τ ∈ Ioo (-ε) ε, ∀ s s', ‖Θ (C τ s)‖ = 1 → Θ (C τ s) = Θ (C 0 s') → b (C 0 s') < b (C τ s) := by
  let P := Ioo (-ε) ε
  let Cp : P → ℝ → ℂ := fun p s => C p s
  have hCp : Continuous fun q : P × ℝ => Cp q.1 q.2 :=
    hC.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨q.1.2, mem_univ _⟩
  choose! S hS hS' using hsurj
  let β : P × sphere (0 : ℂ) 1 → ℝ := fun q => b (C q.1 (S q.1 q.2))
  have hn : ∀ θ : sphere (0 : ℂ) 1, ‖(θ : ℂ)‖ = 1 := fun θ => mem_sphere_zero_iff_norm.1 θ.2
  have hβc : Continuous β := ncu_cont Cp hCp B (fun p s => hCB p p.2 s) Θ b hΘ hb β
    (fun p θ => ⟨S p θ, hS p p.2 θ (hn θ), hS' p p.2 θ (hn θ), rfl⟩) (fun p s s' h => hinj p p.2 s s' h)
  have hβv : ∀ (p : P) (s : ℝ) (h : ‖Θ (C p s)‖ = 1),
      b (C p s) = β (p, ⟨Θ (C p s), mem_sphere_zero_iff_norm.2 h⟩) := by
    intro p s h
    change _ = b (C p (S p (Θ (C p s))))
    rw [hinj p p.2 _ _ (hS' p p.2 _ h)]
  have hβi : ∀ (p p' : P) θ, β (p, θ) = β (p', θ) → p = p' := by
    intro p p' θ h
    refine Subtype.ext (hdisj p p.2 p' p'.2 (S p θ) (S p' θ) ?_)
    exact hΘb _ (hCB p p.2 _) _ (hCB p' p'.2 _)
      ((hS' p p.2 θ (hn θ)).trans (hS' p' p'.2 θ (hn θ)).symm) h
  let o : P := ⟨0, by constructor <;> linarith⟩
  have : ConnectedSpace (sphere (0 : ℂ) 1) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [Complex.rank_real_complex]; norm_num
  -- the sign is constant on each side
  have side : ∀ p : P, p ≠ o → (∀ θ, β (o, θ) < β (p, θ)) ∨ ∀ θ, β (p, θ) < β (o, θ) := by
    intro p hp
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨θ₁, h1⟩, θ₂, h2⟩ := hcon
    have hf : Continuous fun θ => β (p, θ) - β (o, θ) :=
      (hβc.comp (continuous_const.prodMk continuous_id)).sub
        (hβc.comp (continuous_const.prodMk continuous_id))
    obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hf (c := 0) ⟨θ₁, sub_nonpos.2 h1⟩ ⟨θ₂, sub_nonneg.2 h2⟩
    exact hp (hβi _ _ θ (sub_eq_zero.1 hθ))
  have fin : ∀ p : P, (∀ θ, β (o, θ) < β (p, θ)) → ∃ τ ∈ Ioo (-ε) ε, ∀ s s', ‖Θ (C τ s)‖ = 1 →
      Θ (C τ s) = Θ (C 0 s') → b (C 0 s') < b (C τ s) := by
    refine fun p hp => ⟨p, p.2, fun s s' h1 h2 => ?_⟩
    have h3 : ‖Θ (C (o : P) s')‖ = 1 := by rw [← h1, h2]
    have h4 := hβv p s h1
    have h5 := hβv o s' h3
    have h6 : b (C 0 s') = _ := h5
    rw [h4, h6]
    have h7 : (⟨Θ (C (o : P) s'), mem_sphere_zero_iff_norm.2 h3⟩ : sphere (0 : ℂ) 1) =
      ⟨Θ (C p s), mem_sphere_zero_iff_norm.2 h1⟩ := Subtype.ext h2.symm
    rw [h7]
    exact hp _
  let p₁ : P := ⟨ε / 2, by constructor <;> linarith⟩
  let p₂ : P := ⟨-(ε / 2), by constructor <;> linarith⟩
  have hp₁ : p₁ ≠ o := fun h => by have : ε / 2 = 0 := congrArg Subtype.val h
                                   linarith
  have hp₂ : p₂ ≠ o := fun h => by have : -(ε / 2) = 0 := congrArg Subtype.val h
                                   linarith
  rcases side p₁ hp₁ with h1 | h1
  · exact fin p₁ h1
  rcases side p₂ hp₂ with h2 | h2
  · exact fin p₂ h2
  exfalso
  let θ : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let F : P → ℝ := fun p => β (p, θ)
  have hF : Continuous F := hβc.comp (continuous_id.prodMk continuous_const)
  have hFi : Function.Injective F := fun p p' h => hβi p p' θ h
  have hc1 : IsPreconnected {p : P | (0 : ℝ) ≤ p} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : (Subtype.val '' {p : P | (0 : ℝ) ≤ p}) = Ico 0 ε := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨hp, p.2.2⟩
      · intro hx; exact ⟨⟨x, by linarith [hx.1], hx.2⟩, hx.1, rfl⟩
    rw [this]; exact isPreconnected_Ico
  have hc2 : IsPreconnected {p : P | (p : ℝ) ≤ 0} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : (Subtype.val '' {p : P | (p : ℝ) ≤ 0}) = Ioc (-ε) 0 := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p.2.1, hp⟩
      · intro hx; exact ⟨⟨x, hx.1, by linarith [hx.2]⟩, hx.2, rfl⟩
    rw [this]; exact isPreconnected_Ioc
  set v := max (F p₁) (F p₂) with hv
  have hvo : v < F o := max_lt (h1 θ) (h2 θ)
  obtain ⟨q₁, hq₁, e1⟩ := hc1.intermediate_value (a := p₁) (b := o) (by change (0 : ℝ) ≤ ε / 2; linarith)
    (le_refl (0 : ℝ)) hF.continuousOn ⟨le_max_left _ _, hvo.le⟩
  obtain ⟨q₂, hq₂, e2⟩ := hc2.intermediate_value (a := p₂) (b := o) (by change -(ε / 2) ≤ (0 : ℝ); linarith)
    (le_refl (0 : ℝ)) hF.continuousOn ⟨le_max_right _ _, hvo.le⟩
  have h3 := hFi (e1.trans e2.symm)
  subst h3
  have h4 : q₁ = o := Subtype.ext (le_antisymm hq₂ hq₁)
  rw [h4] at e1
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set

private theorem solution (ε : ℝ) (hε : 0 < ε) (C : ℝ → ℝ → ℂ)
    (hC : ContinuousOn (fun q : ℝ × ℝ => C q.1 q.2) (Ioo (-ε) ε ×ˢ univ))
    (B : Set ℂ) (hCB : ∀ τ ∈ Ioo (-ε) ε, ∀ s, C τ s ∈ B) (Θ : ℂ → ℂ) (b : ℂ → ℝ) (hΘ : ContinuousOn Θ B)
    (hb : ContinuousOn b B) (hΘb : ∀ z ∈ B, ∀ z' ∈ B, Θ z = Θ z' → b z = b z' → z = z')
    (hsurj : ∀ τ ∈ Ioo (-ε) ε, ∀ θ : ℂ, ‖θ‖ = 1 → ∃ s ∈ Icc (0 : ℝ) 1, Θ (C τ s) = θ)
    (hinj : ∀ τ ∈ Ioo (-ε) ε, ∀ s s', Θ (C τ s) = Θ (C τ s') → C τ s = C τ s')
    (hdisj : ∀ τ ∈ Ioo (-ε) ε, ∀ τ' ∈ Ioo (-ε) ε, ∀ s s', C τ s = C τ' s' → τ = τ') :
    ∃ τ ∈ Ioo (-ε) ε, ∀ s s', ‖Θ (C τ s)‖ = 1 → Θ (C τ s) = Θ (C 0 s') → b (C 0 s') < b (C τ s) :=
  ncu_out ε hε C hC B hCB Θ b hΘ hb hΘb hsurj hinj hdisj

end

namespace FiniteEnergyPlane

open Metric Set

/-- Let `Θ` and `b` be continuous on `B` and jointly injective there. Consider a continuous family of closed curves `C τ` in `B`, `|τ| < ε`, pairwise disjoint,
on each of which `Θ` takes every value on the unit circle and determines the point. For some `τ`, the curve `C τ` lies strictly above
`C 0`: at points with the same value of `Θ` on the unit circle, `b` is larger on `C τ`. -/
theorem exists_outward_of_disjoint_graphs (ε : ℝ) (hε : 0 < ε) (C : ℝ → ℝ → ℂ)
    (hC : ContinuousOn (fun q : ℝ × ℝ => C q.1 q.2) (Ioo (-ε) ε ×ˢ univ))
    (B : Set ℂ) (hCB : ∀ τ ∈ Ioo (-ε) ε, ∀ s, C τ s ∈ B) (Θ : ℂ → ℂ) (b : ℂ → ℝ) (hΘ : ContinuousOn Θ B)
    (hb : ContinuousOn b B) (hΘb : ∀ z ∈ B, ∀ z' ∈ B, Θ z = Θ z' → b z = b z' → z = z')
    (hsurj : ∀ τ ∈ Ioo (-ε) ε, ∀ θ : ℂ, ‖θ‖ = 1 → ∃ s ∈ Icc (0 : ℝ) 1, Θ (C τ s) = θ)
    (hinj : ∀ τ ∈ Ioo (-ε) ε, ∀ s s', Θ (C τ s) = Θ (C τ s') → C τ s = C τ s')
    (hdisj : ∀ τ ∈ Ioo (-ε) ε, ∀ τ' ∈ Ioo (-ε) ε, ∀ s s', C τ s = C τ' s' → τ = τ') :
    ∃ τ ∈ Ioo (-ε) ε, ∀ s s', ‖Θ (C τ s)‖ = 1 → Θ (C τ s) = Θ (C 0 s') → b (C 0 s') < b (C τ s) := by
  first
  | exact _root_.solution ε hε C hC B hCB Θ b hΘ hb hΘb hsurj hinj hdisj
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
