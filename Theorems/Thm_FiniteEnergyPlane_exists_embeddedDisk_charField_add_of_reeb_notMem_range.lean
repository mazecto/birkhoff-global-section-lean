import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Prescribing an exact change of the characteristic field of an embedded disk on a compact set
where the Reeb field is transverse. Let `e` embed the disk of radius `ρ` into `S`, let `1 < ρ' < ρ`,
and let `K ⊆ ball 0 ρ'` be compact with `R(e z) ∉ im De(z)` for `z ∈ K`. There is `ε > 0` such that
for every smooth `h : ℂ → ℝ` supported in `K` with `|h| < ε` there is an embedded disk `e'` of radius
`ρ'` which equals `e` off `K` and wherever `h` vanishes, whose characteristic field is
`charField e + (∂ₜh, -∂ₛh)` (that is, `e'*λ₀ = e*λ₀ + dh`), whose `ω₀`-area density
`ω₀(∂ₛe', ∂ₜe')` equals that of `e`, and to which the Reeb field is still transverse on `K`. -/
theorem exists_embeddedDisk_charField_add_of_reeb_notMem_range (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ ρ' : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hρ' : 1 < ρ') (hρρ' : ρ' < ρ) (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ')
    (hKR : ∀ z ∈ K, reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' ρ' ∧ (∀ z ∉ K, e' z = e z) ∧
        (∀ z, h z = 0 → e' z = e z) ∧
        (∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) ∧
        (∀ z, omega0 (ds e' z) (dt e' z) = omega0 (ds e z) (dt e z)) ∧
        ∀ z ∈ K, reeb H (e' z) ∉ Set.range (fderiv ℝ e' z) := by
  sorry

end FiniteEnergyPlane
