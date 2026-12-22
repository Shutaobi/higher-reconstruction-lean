import HigherReconstruction.OddRoofPolyDerivative
/-! All Laurent coefficient directions, including the negative Euler
coordinate, are commuting derivations before the exterior extension. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


open HigherReconstruction.FormalSeriesPartial

theorem monomial_prod (r s : ℤ) (x y : MvPowerSeries I k) :
    mon r x * mon s y = mon (r+s) (x*y) :=
  AddMonoidAlgebra.single_mul_single r s x y

theorem monomial_plus (r : ℤ) (x y : MvPowerSeries I k) :
    mon r (x+y) = mon r x + mon r y :=
  (Finsupp.lsingle r : MvPowerSeries I k →ₗ[k] La k I).map_add x y

variable [DecidableEq I] (i j : Option I)

theorem DD_rule (r s : ℤ) (x y : MvPowerSeries I k) :
    DD i (r+s) (x*y) = DD i r x * y + x * DD i s y := by
  cases i with
  | none => simp only [DD,Int.cast_add]; ring
  | some a => exact mul_onSeries a x y

theorem DD_swap (r : ℤ) (x : MvPowerSeries I k) :
    DD i r (DD j r x) = DD j r (DD i r x) := by
  cases i <;> cases j
  · rfl
  · rw [DD,DD,DD,DD,← zsmul_eq_mul,← zsmul_eq_mul,map_neg,map_zsmul]
  · rw [DD,DD,DD,DD,← zsmul_eq_mul,← zsmul_eq_mul,map_neg,map_zsmul]
  exact mixed_partials _ _ _

theorem coefficient_comm (x : La k I) :
    applyCoordinate i (applyCoordinate j x) = applyCoordinate j (applyCoordinate i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,← map_add,← map_add]
  | single r a =>
    change applyCoordinate i (applyCoordinate j (mon r a)) =
      applyCoordinate j (applyCoordinate i (mon r a))
    rw [derivative_mon,derivative_mon,derivative_mon,derivative_mon,DD_swap]

theorem coefficient_rule (x y : La k I) :
    applyCoordinate i (x*y) = (applyCoordinate i x)*y + x*(applyCoordinate i y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,add_mul,add_mul]
    abel
  | single r a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [mul_add,map_add,hu,hv,map_add,mul_add,mul_add]
      abel
    | single s b =>
      change applyCoordinate i (mon r a * mon s b) =
        (applyCoordinate i (mon r a)) * mon s b + mon r a * (applyCoordinate i (mon s b))
      rw [monomial_prod,derivative_mon,derivative_mon,derivative_mon,
        monomial_prod,monomial_prod,DD_rule,monomial_plus]

#print axioms monomial_prod
#print axioms monomial_plus
#print axioms DD_rule
#print axioms DD_swap
#print axioms coefficient_comm
#print axioms coefficient_rule
end HigherReconstruction.OddRoof.DiscChart.Weight
