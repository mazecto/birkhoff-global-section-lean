import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_deriv_sequence_of_clm_family
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary

section




set_option autoImplicit false
namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem contDiffOn_family_of_isJHolomorphicOn_totallyReal_aux {E F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (Φ : ℂ × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ B))
    (L : ℂ → Y →L[ℝ] G) (L' : ℂ → Y →L[ℝ] (ℂ →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ (fun z => L z y) (closedBall 0 1) z = L' z y)
    (hLC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, L z (γ τ) ∈ B ∧ Φ (z, L z (γ τ)) ∈ O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, L z (γ τ))))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, L z (γ τ)) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))) (I ×ˢ closedBall 0 1) := by
  have hSu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  obtain ⟨w, h0, hw⟩ := exists_deriv_sequence_of_clm_family (closedBall (0 : ℂ) 1) hSu Φ B hB hΦ
    L L' C hL hLC I hI γ hγ fun τ hτ z hz => (hγB τ hτ z hz).1
  have h0' : w 0 = fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1)) := funext h0
  rw [← h0']
  refine contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary J O hJ f U hU hf hfinj hfimm
    K hK hKU htr I hI w (fun k => (hw k).1) (fun k => (hw k).2.1) (fun k => (hw k).2.2.1)
    (fun k => (hw k).2.2.2) ?_ ?_ ?_ n
  · intro p hp; rw [h0]; exact (hγB p.1 hp.1 p.2 hp.2).2
  · simpa only [h0] using hhol
  · simpa only [h0] using hbd

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution {E F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (Φ : ℂ × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ B))
    (L : ℂ → Y →L[ℝ] G) (L' : ℂ → Y →L[ℝ] (ℂ →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ (fun z => L z y) (closedBall 0 1) z = L' z y)
    (hLC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, L z (γ τ) ∈ B ∧ Φ (z, L z (γ τ)) ∈ O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, L z (γ τ))))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, L z (γ τ)) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))) (I ×ˢ closedBall 0 1) :=
  contDiffOn_family_of_isJHolomorphicOn_totallyReal_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr Φ B hB hΦ L L' C hL hLC I hI γ hγ hγB hhol hbd n

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- joint regularity of a smooth family of holomorphic disks with totally real boundary. Let `J`
be an almost complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on
an open `U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let
`Φ` be smooth on `D × B` (`D` the closed unit disk, `B ⊆ G` open), `L z : Y → G` bounded linear maps,
uniformly bounded on `D`, such that for every `y` the map `z ↦ L z y` is `C¹` on `D` with derivative
within `D` equal to `L' z y`, `L' z` uniformly bounded on `D`. Let `γ` be smooth on an open `I ⊆ ℝ` and
suppose that for every `τ ∈ I` the map `u_τ = Φ(·, L(·)(γ τ))` is defined on `D` (values of `L z (γ τ)`
in `B`), takes values in `O`, is `J`-holomorphic on the open disk and maps the unit circle into `f(K)`.
Then `(τ, z) ↦ u_τ z` is `Cⁿ` on `I × D` for every `n`. -/
theorem contDiffOn_family_of_isJHolomorphicOn_totallyReal {E F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (Φ : ℂ × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ B))
    (L : ℂ → Y →L[ℝ] G) (L' : ℂ → Y →L[ℝ] (ℂ →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ (fun z => L z y) (closedBall 0 1) z = L' z y)
    (hLC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, L z (γ τ) ∈ B ∧ Φ (z, L z (γ τ)) ∈ O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, L z (γ τ))))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, L z (γ τ)) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))) (I ×ˢ closedBall 0 1) := by
  first
  | exact _root_.solution J O hJ f U hU hf hfinj hfimm K hK hKU htr Φ B hB hΦ L L' C hL hLC I hI γ hγ hγB hhol hbd n
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
