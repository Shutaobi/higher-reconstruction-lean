import HigherReconstruction.DiagonalBRTVCohsStrictDgReadback31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralHZero31

/-! The verified graded Fold is a strict dg map to the original literal
matrix table, before any dg localization or quasi-fully faithful claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]

def actualCohsFoldLiteralDgReadback31 (F : P k I) :
    Table.CohsStrictDgReadback31 (actualKoszulFiniteProjectiveCohsTable31 F)
      (Z2.literal (algebraMap k (P k I)) F).dg where
  toClosedHZeroReadback31 := actualCohsFoldLiteralReadback31 F
  mul {A B C p q n} h x y := actualCohsFoldLiteral_mul31 A B C (p:=p) (q:=q) (n:=n) h x y

def actualCohsFoldLiteralEndMorphism31 (F : P k I) (A : actualKoszulFiniteProjectiveObj31 F) :
    DiagonalDGA.Morphism (RingHom.id k) ((actualKoszulFiniteProjectiveCohsTable31 F).atLabel A)
      ((Z2.literal (algebraMap k (P k I)) F).dg.atLabel (actualCohsFoldLabel31 A)) :=
  (actualCohsFoldLiteralDgReadback31 F).endMorphism31 A

#print axioms actualCohsFoldLiteralDgReadback31
#print axioms actualCohsFoldLiteralEndMorphism31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
