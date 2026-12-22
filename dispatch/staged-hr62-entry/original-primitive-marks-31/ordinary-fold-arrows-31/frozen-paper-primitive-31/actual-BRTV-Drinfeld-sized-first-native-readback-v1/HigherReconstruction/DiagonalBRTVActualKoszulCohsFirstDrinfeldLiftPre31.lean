import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicPre31

/-! Applicability to the actual ambient and acyclic full subcategory
of Drinfeld's construction, at the size allowing its literal words.
The field is the original k and the same labels are retained. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftTable_pretriangulated31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstDrinfeldLiftAmbientPre31 (F : P k I) :
    (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).Pretriangulated :=
  liftTable_pretriangulated31 actualKoszulCohsProjectivePretriangulated31

theorem actualKoszulCohsFirstDrinfeldLiftAcyclicPre31 (F : P k I) :
    ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).full
      (fun A : ActualKoszulCohsAcyclicObj31 F => A.val)).Pretriangulated :=
  liftTable_pretriangulated31 (T:=actualKoszulCohsAcyclicTable31 F) actualKoszulCohsAcyclicPretriangulated31

#print axioms actualKoszulCohsFirstDrinfeldLiftAmbientPre31
#print axioms actualKoszulCohsFirstDrinfeldLiftAcyclicPre31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
