import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicNativeClasses31
import HigherReconstruction.DiagonalBRTVTableHomLiftMatchRetraction31

/-! A Match over the literal lift preserves the original acyclic label:
the generic calculation hands over only its exact original classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftedMatchHZero_retract_elim31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohs_acyclic_of_liftedMatch31
    (m : (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).Match A B)
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain :=
  liftedMatchHZero_retract_elim31 (actualKoszulFiniteProjectiveCohsTable31 F) m
    (fun f g h => actualKoszulCohs_acyclic_of_nativeClassRetraction31 (A:=A) (B:=B) f g h hB)

#print axioms actualKoszulCohs_acyclic_of_liftedMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
