import HigherReconstruction.DiagonalBRTVTableFullPreLabelWitness31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicShiftLabel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicConeLabel31

/-! The exact acyclic full subcategory killed by Drinfeld, not any
replacement of the native Cohs tables. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k]

variable {F : P k I}

theorem actualKoszulCohsAcyclicPretriangulated31 :
    (actualKoszulCohsAcyclicTable31 F).Pretriangulated :=
  Table.fullPretriangulated_of_labelWitness31
    (L:=actualKoszulFiniteProjectiveCohsTable31 F)
    (fun A n => ⟨actualKoszulCohsAcyclicShiftLabel31 A n,actualKoszulCohsAcyclicShiftLabel_has31 A n⟩)
    actualKoszulCohsAcyclicConeLabel_has31

#print axioms actualKoszulCohsAcyclicPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
