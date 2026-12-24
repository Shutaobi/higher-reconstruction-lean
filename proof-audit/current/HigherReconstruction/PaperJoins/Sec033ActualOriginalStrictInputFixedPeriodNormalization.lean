import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.HHBarRouteScalar

/-! The actual strict original Taylor array fixes the translated vacuum
at the chosen period because its unit is literal and *all* slots are
balanced. The associated graded normalization inherits the same
period; there is no free scalar. In odd type the square of lambda is
one, without requiring q itself to have fixed sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
open Clifford
open scoped Classical
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

omit [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem relativeVacuumPeriod33 {A B : Type*} (s : ℤ) {u : A} {v : B}
    (c : List (A×ℤ)→Letters k (B×ℤ))
    (hc : RelativePeriodArray33 s c) (hunit : HHBarMap.Strict (u,0) (v,0) c) :
    c [(u,s)]=Finsupp.single (v,s) 1 := by
  have e := hc [] [] u 0 1
  simp only [List.nil_append,mul_one,zero_add] at e
  rw [hunit.unit,shift_single,zero_add] at e
  exact e

namespace Palette
variable (P : Palette k I) (Q : Palette k J)

theorem relativeEvenInput_fixedPeriod33 {s : List (P.S×ℤ)→Letters k (P.S×ℤ)}
    {t : List (Q.S×ℤ)→Letters k (Q.S×ℤ)}
    {c : List (P.S×ℤ)→Letters k (Q.S×ℤ)}
    (a : Taylor.Input P.evenFrame Q.evenFrame c s t)
    (hc : RelativePeriodArray33 1 c) (hunit : HHBarMap.Strict (P.u,0) (Q.u,0) c) :
    a.even.toStrict.e (U k I)=U k J := by
  have h := a.even_bar.2.1
  have coeff : c [(P.u,1)] (Q.u,1)=(evenScalar a.even.toStrict).val := by
    apply select_zero Q.evenFrame (Q.u,1) Q.size_unit
    rw [←a.basis (P.u,1),P.U_label,Q.U_label]
    exact even_nil.mp h
  rw [relativeVacuumPeriod33 1 c hc hunit,Finsupp.single_eq_same] at coeff
  rw [(even_formula a.even.toStrict).2.2.1,←coeff,one_smul]

theorem relativeOddInput_fixedPeriod33 {s : List (P.S×ℤ)→Letters k (P.S×ℤ)}
    {t : List (Q.S×ℤ)→Letters k (Q.S×ℤ)}
    {c : List (P.S×ℤ)→Letters k (Q.S×ℤ)}
    (a : Taylor.Input P.oddFrame Q.oddFrame c s t)
    (hc : RelativePeriodArray33 2 c) (hunit : HHBarMap.Strict (P.u,0) (Q.u,0) c) :
    a.odd.toStrict.e (base (U k I))=base (U k J) := by
  have h := a.odd_bar.2.2.1
  have coeff : c [(P.u,2)] (Q.u,2)=(lambda a.odd.toStrict).val^2 := by
    apply select_zero Q.oddFrame (Q.u,2) Q.size_unit
    rw [←a.basis (P.u,2),P.QQ_label,Q.QQ_label]
    exact odd_nil.mp h
  rw [relativeVacuumPeriod33 2 c hc hunit,Finsupp.single_eq_same] at coeff
  rw [(odd_formula a.odd.toStrict).2.2.2.2.1,←coeff,one_smul]

end Palette

#print axioms relativeVacuumPeriod33
#print axioms Palette.relativeEvenInput_fixedPeriod33
#print axioms Palette.relativeOddInput_fixedPeriod33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
