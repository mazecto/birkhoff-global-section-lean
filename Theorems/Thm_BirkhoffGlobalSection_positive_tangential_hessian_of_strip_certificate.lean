import Definitions.Def_BirkhoffGlobalSection_StripCertificate

namespace BirkhoffGlobalSection

open StripCheck in
/-- If the finite test `certOK` succeeds for the mass ratios `m1/S` and `m2/S`, then for every mass ratio
between them the selected component at energy `firstCriticalValue μ - 1/50` has positive tangential
Hessian. -/
theorem positive_tangential_hessian_of_strip_certificate (m1 C1 p1 m2 C2 p2 h : Int) (t b : T)
    (hok : certOK m1 C1 p1 m2 C2 p2 h t b = true)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlo : (m2 : ℝ) / S ≤ μ) (hhi : μ ≤ (m1 : ℝ) / S) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by sorry

end BirkhoffGlobalSection
