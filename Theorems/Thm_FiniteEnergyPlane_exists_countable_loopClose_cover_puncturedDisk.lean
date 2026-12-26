import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Countable covers of punctured disks by closeness neighbourhoods that also control a loop. Let `H` be a strictly star-shaped level
on which every periodic Reeb orbit of period at most `C` is nondegenerate, and let `Λ` be a separable
normed group. Let `B` be a set of triples `(p, Γ, u)` with `Γ` a finite subset of the open unit disk and `u`
continuous and nonvanishing on the closed unit disk minus `Γ`, with a negative end at every `z ∈ Γ`,
nondegenerately asymptotic to an orbit of period at most `C`. For `η > 0` say that `b = (p, Γ, u)` is
`η`-close to `s = (p₀, Γ₀, u₀)` when, writing `φ y = (aCoord H y, proj H y) ∈ ℝ × V n`:
* `‖p - p₀‖ < η`;
* some bijection `σ : Γ ≃ Γ₀` moves each puncture by less than `η`, and at each `z ∈ Γ` the ends agree to
  within `η` in cylindrical coordinates: `dist (φ (u (cylEndAt z s t))) (φ (u₀ (cylEndAt (σ z) s t))) < η`
  whenever `e^{-2πs} < 2η`;
* `dist (φ (u z)) (φ (u₀ z)) < η` at every point `z` of the closed unit disk at distance at least `η` from
  `Γ ∪ Γ₀`.

Let moreover `L` assign to every triple a loop `L b : ℝ → ℂ`, continuous and `1`-periodic for `b ∈ B`.
Then for every positive function `ε` on `B` there is a countable `S ⊆ B` such that every `b ∈ B` is
`η`-close to some `s ∈ S` with `dist (L b t) (L s t) < η` for all `t`, for some `0 < η ≤ ε s`. -/
theorem exists_countable_loopClose_cover_puncturedDisk {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    {Λ : Type} [NormedAddCommGroup Λ] [TopologicalSpace.SeparableSpace Λ]
    (B : Set (Λ × Finset ℂ × (ℂ → V n)))
    (hB : ∀ b ∈ B, (b.2.1 : Set ℂ) ⊆ ball 0 1 ∧ ContinuousOn b.2.2 (closedBall 0 1 \ b.2.1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ b.2.1, b.2.2 z ≠ 0) ∧
      ∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))
    (L : Λ × Finset ℂ × (ℂ → V n) → ℝ → ℂ)
    (hL : ∀ b ∈ B, Continuous (L b) ∧ Function.Periodic (L b) 1)
    (ε : Λ × Finset ℂ × (ℂ → V n) → ℝ) (hε : ∀ b ∈ B, 0 < ε b) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η) ∧
      ∀ t : ℝ, dist (L b t) (L s t) < η := by
  sorry

end FiniteEnergyPlane
