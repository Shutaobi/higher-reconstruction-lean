import HigherReconstruction.DiagonalBRTVDrinfeldWordExprActualLiteral31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondChosenLiteralDrinfeld34_31

/-! Use the internally constructed seed at exactly the native source
and marked labels. The published ordinary comparison is still supplied
by the explicit Drinfeld 3.4 statement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable)
open Table.DrinfeldWordExpr31 (exprSmallFreeModel31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def actualKoszulCohsConstructedFirstSeed31 (F : P k I) : ActualKoszulCohsFirstDrinfeldLiftModel31 F :=
  exprSmallFreeModel31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))
    (fun A => Acyclic A.val.base.cochain)

def actualKoszulCohsConstructedSecondSeed31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁ :=
  exprSmallFreeModel31 Q₁.dg (nativeKoszulPerfectProjectiveLabel31 s)

def actualKoszulCohsConstructedSecondLiteral31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁ :=
  actualKoszulCohsSecondChosenLiteral31 s Q₁ (actualKoszulCohsConstructedSecondSeed31 s Q₁)

def actualKoszulCohsConstructedSecondLiteralCarrier31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    (actualKoszulCohsConstructedSecondLiteral31 s Q₁).ActualLiteralCarrierRead31 :=
  actualKoszulCohsSecondChosenLiteralCarrier31 s Q₁ (actualKoszulCohsConstructedSecondSeed31 s Q₁)

theorem actualKoszulCohsConstructedSecondLiteral_isLocalization31
    (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F))
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁
      (actualKoszulCohsConstructedSecondLiteral31 s Q₁)).IsLocalization
        (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁) :=
  actualKoszulCohsSecondChosenLiteral_isLocalization_of_Drinfeld34_31 s Q₁ a h₁
    (actualKoszulCohsConstructedSecondSeed31 s Q₁) hNamed hMap

#print axioms actualKoszulCohsConstructedFirstSeed31
#print axioms actualKoszulCohsConstructedSecondSeed31
#print axioms actualKoszulCohsConstructedSecondLiteral31
#print axioms actualKoszulCohsConstructedSecondLiteralCarrier31
#print axioms actualKoszulCohsConstructedSecondLiteral_isLocalization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
