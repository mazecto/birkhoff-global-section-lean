import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

/-- Hryniewicz (2014), Lemma 3.13. Let `P` be a prime periodic Reeb orbit on a strictly star-shaped level in `ℝ⁴` such that
every periodic orbit of period at most that of `P` is nondegenerate with Conley–Zehnder index at least `3`. If there is an
embedded fast finite-energy `J̃₀`-holomorphic plane asymptotic to `P` for one compatible `J₀`, then there is one for every
compatible `J`. -/
theorem exists_embedded_fastPlane_of_isCompatibleXiStructure (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J₀ u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ u : ℂ → V 1, IsFastPlane H J u ∧ IsNondegenerateEnd H u cylInf P 1 ∧ IsEmbeddedPlane u := by
  sorry

end FiniteEnergyPlane
