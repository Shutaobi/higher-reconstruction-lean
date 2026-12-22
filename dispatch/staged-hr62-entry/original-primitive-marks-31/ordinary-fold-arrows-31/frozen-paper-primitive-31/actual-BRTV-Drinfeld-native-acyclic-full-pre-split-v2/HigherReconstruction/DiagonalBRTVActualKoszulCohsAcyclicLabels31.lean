import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31

/-! The full acyclic source keeps exactly the original projective
Cohs object labels and records underlying acyclicity as property. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k]

abbrev ActualKoszulCohsAcyclicObj31 (F : P k I) :=
  {A : actualKoszulFiniteProjectiveObj31 F // Acyclic A.val.base.cochain}

def actualKoszulCohsAcyclicTable31 (F : P k I) :
    Table.{u,u,u+1} k (ActualKoszulCohsAcyclicObj31 F) :=
  (actualKoszulFiniteProjectiveCohsTable31 F).full (fun A => A.val)

#print axioms actualKoszulCohsAcyclicTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
