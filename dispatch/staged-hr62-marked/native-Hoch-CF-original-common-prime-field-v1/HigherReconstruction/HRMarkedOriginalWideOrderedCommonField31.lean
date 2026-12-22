import HigherReconstruction.HRMarkedCFCommonCoefficientField31
import HigherReconstruction.HRMarkedOriginalWideOrderedSelection31

/-! Keep the same measured CF packet and Taylor coefficient rule.
The common field supplies both the original-field side of the
actual selector and the right coefficient inclusion accepted by
the verified CF transport. No comparison or real-law witness is
manufactured by the field construction. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open ContactDescent.Small
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OddRoof DiscChart.Weight PolyComparison PolyComparison.Flow
universe z
variable {k l I R : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R]
  (E : Equation k I R) (M : Morse k)
  {K : Type z} [Field K] [LinearOrder K]
  (μ : Star.Analytic K l)
  (law : Unsuspend.PropositionA5 μ (E.orderA5 M) (E.orderedA5 M l))
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500

include law in
theorem originalWideOrderedTest_overCommonField31 (D : CFCommonCoefficientField31 k l) :
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    Ordinary.Test (E.originalWideOrderedProgram31 M μ D.right) := by
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  exact E.originalWideOrderedTest31 M μ D.right law

include law in
theorem originalWideOrderedCommonField_exists31 :
    ∃ D : CFCommonCoefficientField31 k l,
      letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
      Universal k D.L ∧ Ordinary.Test (E.originalWideOrderedProgram31 M μ D.right) := by
  obtain ⟨D⟩ := cfCommonCoefficientField_exists31 k l
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  exact ⟨D,cfCommonCoefficientField_universal31 D,E.originalWideOrderedTest_overCommonField31 M μ law D⟩

#print axioms originalWideOrderedTest_overCommonField31
#print axioms originalWideOrderedCommonField_exists31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
