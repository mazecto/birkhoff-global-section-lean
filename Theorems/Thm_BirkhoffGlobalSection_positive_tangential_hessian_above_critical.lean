import Definitions.Def_BirkhoffGlobalSection
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_00a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_00b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_01a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_01b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_02a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_02b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_03a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_03b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_04a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_04b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_05a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_05b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_06a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_06b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_07a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_07b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_08
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_09
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_10
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_11
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_12
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_13
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_14
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_15
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_16
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_17
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_18
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_19
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_20
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_21
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_22a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_22b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_23a
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_23b
import Theorems.Thm_BirkhoffGlobalSection_positive_tangential_hessian_above_critical_range_24

section




namespace BirkhoffGlobalSection.StripFinal

open BirkhoffGlobalSection

private theorem above_aux (μ : ℝ) (hμ0 : 0 < μ) (hμhalf : μ ≤ 1 / 2) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by
  rcases le_total (8022090 / 16777216) μ with h00a | h00a
  · exact positive_tangential_hessian_above_critical_range_00a μ hμ0 h00a (by linarith)
  rcases le_total (7452035 / 16777216) μ with h00b | h00b
  · exact positive_tangential_hessian_above_critical_range_00b μ hμ0 h00b h00a
  rcases le_total (6811918 / 16777216) μ with h01a | h01a
  · exact positive_tangential_hessian_above_critical_range_01a μ hμ0 h01a h00b
  rcases le_total (6496992 / 16777216) μ with h01b | h01b
  · exact positive_tangential_hessian_above_critical_range_01b μ hμ0 h01b h01a
  rcases le_total (5997164 / 16777216) μ with h02a | h02a
  · exact positive_tangential_hessian_above_critical_range_02a μ hμ0 h02a h01b
  rcases le_total (5694985 / 16777216) μ with h02b | h02b
  · exact positive_tangential_hessian_above_critical_range_02b μ hμ0 h02b h02a
  rcases le_total (5472245 / 16777216) μ with h03a | h03a
  · exact positive_tangential_hessian_above_critical_range_03a μ hμ0 h03a h02b
  rcases le_total (5198905 / 16777216) μ with h03b | h03b
  · exact positive_tangential_hessian_above_critical_range_03b μ hμ0 h03b h03a
  rcases le_total (4865782 / 16777216) μ with h04a | h04a
  · exact positive_tangential_hessian_above_critical_range_04a μ hμ0 h04a h03b
  rcases le_total (4622601 / 16777216) μ with h04b | h04b
  · exact positive_tangential_hessian_above_critical_range_04b μ hμ0 h04b h04a
  rcases le_total (4327113 / 16777216) μ with h05a | h05a
  · exact positive_tangential_hessian_above_critical_range_05a μ hμ0 h05a h04b
  rcases le_total (4111955 / 16777216) μ with h05b | h05b
  · exact positive_tangential_hessian_above_critical_range_05b μ hμ0 h05b h05a
  rcases le_total (3851101 / 16777216) μ with h06a | h06a
  · exact positive_tangential_hessian_above_critical_range_06a μ hμ0 h06a h05b
  rcases le_total (3538092 / 16777216) μ with h06b | h06b
  · exact positive_tangential_hessian_above_critical_range_06b μ hμ0 h06b h06a
  rcases le_total (3313112 / 16777216) μ with h07a | h07a
  · exact positive_tangential_hessian_above_critical_range_07a μ hμ0 h07a h06b
  rcases le_total (3043916 / 16777216) μ with h07b | h07b
  · exact positive_tangential_hessian_above_critical_range_07b μ hμ0 h07b h07a
  rcases le_total (2726459 / 16777216) μ with h08 | h08
  · exact positive_tangential_hessian_above_critical_range_08 μ hμ0 h08 h07b
  rcases le_total (2502349 / 16777216) μ with h09 | h09
  · exact positive_tangential_hessian_above_critical_range_09 μ hμ0 h09 h08
  rcases le_total (2239007 / 16777216) μ with h10 | h10
  · exact positive_tangential_hessian_above_critical_range_10 μ hμ0 h10 h09
  rcases le_total (2053677 / 16777216) μ with h11 | h11
  · exact positive_tangential_hessian_above_critical_range_11 μ hμ0 h11 h10
  rcases le_total (1836507 / 16777216) μ with h12 | h12
  · exact positive_tangential_hessian_above_critical_range_12 μ hμ0 h12 h11
  rcases le_total (1587194 / 16777216) μ with h13 | h13
  · exact positive_tangential_hessian_above_critical_range_13 μ hμ0 h13 h12
  rcases le_total (1421634 / 16777216) μ with h14 | h14
  · exact positive_tangential_hessian_above_critical_range_14 μ hμ0 h14 h13
  rcases le_total (1231713 / 16777216) μ with h15 | h15
  · exact positive_tangential_hessian_above_critical_range_15 μ hμ0 h15 h14
  rcases le_total (1027743 / 16777216) μ with h16 | h16
  · exact positive_tangential_hessian_above_critical_range_16 μ hμ0 h16 h15
  rcases le_total (876666 / 16777216) μ with h17 | h17
  · exact positive_tangential_hessian_above_critical_range_17 μ hμ0 h17 h16
  rcases le_total (710482 / 16777216) μ with h18 | h18
  · exact positive_tangential_hessian_above_critical_range_18 μ hμ0 h18 h17
  rcases le_total (535433 / 16777216) μ with h19 | h19
  · exact positive_tangential_hessian_above_critical_range_19 μ hμ0 h19 h18
  rcases le_total (425850 / 16777216) μ with h20 | h20
  · exact positive_tangential_hessian_above_critical_range_20 μ hμ0 h20 h19
  rcases le_total (312312 / 16777216) μ with h21 | h21
  · exact positive_tangential_hessian_above_critical_range_21 μ hμ0 h21 h20
  rcases le_total (202584 / 16777216) μ with h22a | h22a
  · exact positive_tangential_hessian_above_critical_range_22a μ hμ0 h22a h21
  rcases le_total (140491 / 16777216) μ with h22b | h22b
  · exact positive_tangential_hessian_above_critical_range_22b μ hμ0 h22b h22a
  rcases le_total (83259 / 16777216) μ with h23a | h23a
  · exact positive_tangential_hessian_above_critical_range_23a μ hμ0 h23a h22b
  rcases le_total (9178 / 16777216) μ with h23b | h23b
  · exact positive_tangential_hessian_above_critical_range_23b μ hμ0 h23b h23a
  exact positive_tangential_hessian_above_critical_range_24 μ hμ0 (by linarith) h23b

end BirkhoffGlobalSection.StripFinal

open BirkhoffGlobalSection

private theorem solution (μ : ℝ) (hμ0 : 0 < μ) (hμhalf : μ ≤ 1 / 2) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) :=
  BirkhoffGlobalSection.StripFinal.above_aux μ hμ0 hμhalf

end

namespace BirkhoffGlobalSection

/-- Convexity on the heavy-primary side at a fixed distance from the critical energy: for
`0 < μ ≤ 1/2` and `c = 1/50 - firstCriticalValue μ`, the Levi-Civita Hamiltonian has positive tangential
Hessian along the selected component. -/
theorem positive_tangential_hessian_above_critical (μ : ℝ) (hμ0 : 0 < μ) (hμhalf : μ ≤ 1 / 2) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ (1 / 50 - firstCriticalValue μ))
      (leftEnergyComponent μ (1 / 50 - firstCriticalValue μ)) := by
  first
  | exact _root_.solution μ hμ0 hμhalf
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
