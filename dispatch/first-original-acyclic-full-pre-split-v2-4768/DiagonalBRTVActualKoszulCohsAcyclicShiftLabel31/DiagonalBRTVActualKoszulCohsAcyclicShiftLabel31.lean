import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicLabels31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveShiftCycles31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsShiftAcyclic31

/-! Carry the originally verified signed shift into an acyclic label;
the shift equation is on the unreduced original Table throughout. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k]

variable {F : P k I}

def actualKoszulCohsAcyclicShiftLabel31 (A : ActualKoszulCohsAcyclicObj31 F) (n : ℤ) :
    ActualKoszulCohsAcyclicObj31 F :=
  ⟨actualKoszulCohsProjectiveShift31 A.val n,actualKoszulCohsShift_acyclic31 A.val.val n A.property⟩

theorem actualKoszulCohsAcyclicShiftLabel_has31 (A : ActualKoszulCohsAcyclicObj31 F) (n : ℤ) :
    (actualKoszulFiniteProjectiveCohsTable31 F).Shift
      (actualKoszulCohsAcyclicShiftLabel31 A n).val A.val n :=
  actualKoszulCohsProjectiveShift_has31 A.val n

#print axioms actualKoszulCohsAcyclicShiftLabel31
#print axioms actualKoszulCohsAcyclicShiftLabel_has31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
