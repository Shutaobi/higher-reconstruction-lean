import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLift31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreActualLiteralCarrier31

/-! Choose the actual literal second quotient at the *same* first model
and *same* native perfect labels. Its actual graded word carrier is a
constructed equivalence. The old strict Fold extension is restricted
by the true inclusion, with no replacement of a chosen marked value.
This does not prove localization of an arbitrary larger ambient model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

def actualKoszulCohsSecondChosenLiteral31 : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁ :=
  Q₂.wordCoreModel31

def actualKoszulCohsSecondChosenLiteralCarrier31 :
    (actualKoszulCohsSecondChosenLiteral31 s Q₁ Q₂).ActualLiteralCarrierRead31 :=
  Q₂.wordCoreActualLiteralCarrier31

theorem actualKoszulCohsSecondChosenLiteralFold_read31 (a : Affine F)
    (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ)
    (x : ((actualKoszulCohsSecondChosenLiteral31 s Q₁ Q₂).dg.hom A B).X n) :
    ((actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁
      (actualKoszulCohsSecondChosenLiteral31 s Q₁ Q₂) a).map A B).app n x =
      ((actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a).map A B).app n
        ((Q₂.wordCoreInclusion31.map A B).app n x) := rfl

#print axioms actualKoszulCohsSecondChosenLiteral31
#print axioms actualKoszulCohsSecondChosenLiteralCarrier31
#print axioms actualKoszulCohsSecondChosenLiteralFold_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
