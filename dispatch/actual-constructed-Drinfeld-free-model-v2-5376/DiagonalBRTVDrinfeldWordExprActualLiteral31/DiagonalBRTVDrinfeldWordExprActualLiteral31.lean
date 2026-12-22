import HigherReconstruction.DiagonalBRTVDrinfeldWordExprFreeModel31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreActualLiteralCarrier31

/-! Same labels and actual marked contractions, with internally constructed
model existence and its verified literal graded carrier. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def constructedLiteralDrinfeld31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) :
    ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy :=
  (exprSmallFreeModel31 L Acy).wordCoreModel31

def constructedLiteralDrinfeldCarrier31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) :
    (constructedLiteralDrinfeld31 L Acy).ActualLiteralCarrierRead31 :=
  (exprSmallFreeModel31 L Acy).wordCoreActualLiteralCarrier31

#print axioms constructedLiteralDrinfeld31
#print axioms constructedLiteralDrinfeldCarrier31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
