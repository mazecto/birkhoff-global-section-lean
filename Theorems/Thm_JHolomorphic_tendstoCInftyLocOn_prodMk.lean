import Definitions.Def_JHolomorphic_Setting
import Mathlib

section




namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem tendstoCInftyLocOn_prodMk_aux {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set X}
    (hO : IsOpen O) (f : ℕ → X → Y) (f₀ : X → Y) (g : ℕ → X → Z) (g₀ : X → Z)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O) (hf₀ : ContDiffOn ℝ ∞ f₀ O)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) O) (hg₀ : ContDiffOn ℝ ∞ g₀ O)
    (hff : TendstoCInftyLocOn f f₀ O) (hgg : TendstoCInftyLocOn g g₀ O) :
    TendstoCInftyLocOn (fun k x => (f k x, g k x)) (fun x => (f₀ x, g₀ x)) O := by
  have key : ∀ (a : X → Y) (b : X → Z), ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ b O → ∀ (m : ℕ), ∀ x ∈ O,
      iteratedFDeriv ℝ m (fun x => (a x, b x)) x = (iteratedFDeriv ℝ m a x).prod (iteratedFDeriv ℝ m b x) :=
    fun a b ha hb m x hx => iteratedFDeriv_prodMk (ha.contDiffAt (hO.mem_nhds hx)) (hb.contDiffAt (hO.mem_nhds hx))
      (by exact_mod_cast le_top)
  intro K hKO hK m
  have h1 := hff K hKO hK m
  have h2 := hgg K hKO hK m
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with k hk1 hk2 x hx
  rw [key _ _ hf₀ hg₀ m x (hKO hx), key _ _ (hf k) (hg k) m x (hKO hx), dist_eq_norm]
  have e : (iteratedFDeriv ℝ m f₀ x).prod (iteratedFDeriv ℝ m g₀ x) -
      (iteratedFDeriv ℝ m (f k) x).prod (iteratedFDeriv ℝ m (g k) x) =
      (iteratedFDeriv ℝ m f₀ x - iteratedFDeriv ℝ m (f k) x).prod
        (iteratedFDeriv ℝ m g₀ x - iteratedFDeriv ℝ m (g k) x) := by
    ext v <;> simp
  rw [e, ContinuousMultilinearMap.opNorm_prod]
  have h3 := hk1 x hx
  have h4 := hk2 x hx
  rw [dist_eq_norm] at h3 h4
  exact max_lt h3 h4

end JHolomorphic

open JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem solution {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set X}
    (hO : IsOpen O) (f : ℕ → X → Y) (f₀ : X → Y) (g : ℕ → X → Z) (g₀ : X → Z)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O) (hf₀ : ContDiffOn ℝ ∞ f₀ O)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) O) (hg₀ : ContDiffOn ℝ ∞ g₀ O)
    (hff : TendstoCInftyLocOn f f₀ O) (hgg : TendstoCInftyLocOn g g₀ O) :
    TendstoCInftyLocOn (fun k x => (f k x, g k x)) (fun x => (f₀ x, g₀ x)) O :=
  tendstoCInftyLocOn_prodMk_aux hO f f₀ g g₀ hf hf₀ hg hg₀ hff hgg

end

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Pairs of `C^∞_loc`-convergent sequences. Let `f k → f₀` and `g k → g₀` in `C^∞_loc(O)` be smooth maps on the open set
`O ⊆ X` with values in `Y` and `Z`. Then `x ↦ (f k x, g k x)` converges to `x ↦ (f₀ x, g₀ x)` in `C^∞_loc(O)`. -/
theorem tendstoCInftyLocOn_prodMk {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set X}
    (hO : IsOpen O) (f : ℕ → X → Y) (f₀ : X → Y) (g : ℕ → X → Z) (g₀ : X → Z)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O) (hf₀ : ContDiffOn ℝ ∞ f₀ O)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) O) (hg₀ : ContDiffOn ℝ ∞ g₀ O)
    (hff : TendstoCInftyLocOn f f₀ O) (hgg : TendstoCInftyLocOn g g₀ O) :
    TendstoCInftyLocOn (fun k x => (f k x, g k x)) (fun x => (f₀ x, g₀ x)) O := by
  first
  | exact _root_.solution hO f f₀ g g₀ hf hf₀ hg hg₀ hff hgg
  | (apply _root_.solution <;> assumption)

end JHolomorphic
