import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFold31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldOrdinary31

/-! The actual first Drinfeld Fold extension reads on the exact
ordinary H⁰ source as the same original strict Fold functor; this
follows from its all-degree source-generator computation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

abbrev actualKoszulCohsFirstDrinfeldIngressReadback31 (Q : ActualKoszulCohsFirstDrinfeldModel31 F) :=
  Q.ingress.toCohsDgReadback31

def actualKoszulCohsFirstDrinfeldFoldHZero31 (Q : ActualKoszulCohsFirstDrinfeldModel31 F) :
    Table.OriginalHZeroObj31 Q.dg ⥤ Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  Table.closedHZeroReadbackFunctor31 (actualKoszulCohsFirstDrinfeldFold31 Q).toCohsDgReadback31.toClosedHZeroReadback31

def actualKoszulCohsFirstDrinfeldFoldPreHZero31 (Q : ActualKoszulCohsFirstDrinfeldModel31 F) :
    actualKoszulCohsFirstDrinfeldProjectionHZero31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q) ⋙
      actualKoszulCohsFirstDrinfeldFoldHZero31 Q ≅ actualCohsFoldLiteralHZeroFunctor31 F :=
  Table.strictConeFunctorHZeroCompIso31 Q.ingress (actualKoszulCohsFirstDrinfeldFold31 Q)
    (actualKoszulCohsFoldConeFunctor31 F)
    (actualKoszulCohsFirstDrinfeldFold_source31 Q)

#print axioms actualKoszulCohsFirstDrinfeldFoldHZero31
#print axioms actualKoszulCohsFirstDrinfeldFoldPreHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
