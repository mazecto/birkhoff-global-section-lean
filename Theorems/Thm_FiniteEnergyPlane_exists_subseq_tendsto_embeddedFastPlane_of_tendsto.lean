import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Compactness of embedded fast planes for converging contact forms, with a possibly degenerate limit (Hryniewicz (2014),
§ 3.3, proof of Lemma 3.14). Let `Hs k → H` and `Js k → J` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels and compatible
structures. Let `P` be a prime periodic Reeb orbit of `H` of Conley–Zehnder index at least `3`, and let `Ps k` be periodic
orbits of `Hs k` with the same image and the same period. Suppose that every periodic orbit of `H` with another image
links `P` non-trivially (`P` is given as the orbit `P'` of the Hamiltonian flow), and let `γ > 0` be smaller than
every period of `H`. Let `K ⊂ ℝ⁴ \ {0}` be compact and disjoint from the cone over the image of `P`. Then every sequence
`u k ∈ Λ(K, Ps k)` of embedded fast finite-energy planes for `(Hs k, Js k)` with `dλ`-energy `γ` outside the unit disk has a
subsequence converging in `C^∞_loc(ℂ)` to an element of `Λ(K, P)` for `(H, J)`. -/
theorem exists_subseq_tendsto_embeddedFastPlane_of_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (γ : ℝ) (hγ : 0 < γ) (hγT : ∀ Q : ReebOrbit H, γ < Q.T)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K) (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ embeddedFastPlaneSet (Hs k) (Js k) (Ps k) K γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ embeddedFastPlaneSet H J P K γ,
      JHolomorphic.TendstoCInftyLocOn (fun k => u (φ k)) v Set.univ := by
  sorry

end FiniteEnergyPlane
