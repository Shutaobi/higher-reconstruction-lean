import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLift31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31

/-! The genuine sized second strict extension reads back on every
actual first-quotient H⁰ arrow as the original sized first Fold.
No ordinary localization or quasi-equivalence is inferred here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4300

private abbrev secondFoldHZeroTargetLift31 (F : P k I) :=
  liftTable (Z2.literal (algebraMap k (P k I)) F).dg

def actualKoszulCohsSecondDrinfeldHZeroIngress31 :
    Table.OriginalHZeroObj31 Q₁.dg ⥤ Table.OriginalHZeroObj31 Q₂.dg :=
  Table.closedHZeroReadbackFunctor31 Q₂.ingress.toCohsDgReadback31.toClosedHZeroReadback31

def actualKoszulCohsSecondDrinfeldFoldHZero31 (a : Affine F) :
    Table.OriginalHZeroObj31 Q₂.dg ⥤ Table.OriginalHZeroObj31 (secondFoldHZeroTargetLift31 F) :=
  Table.closedHZeroReadbackFunctor31 ((actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a).toCohsDgReadback31.toClosedHZeroReadback31)

def actualKoszulCohsSecondDrinfeldFoldPreHZero31 (a : Affine F) :
    actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙
      actualKoszulCohsSecondDrinfeldFoldHZero31 s Q₁ Q₂ a ≅
    Table.closedHZeroReadbackFunctor31 ((actualKoszulCohsFirstDrinfeldFoldLift31 Q₁).toCohsDgReadback31.toClosedHZeroReadback31) :=
  Table.strictConeFunctorHZeroCompIso31 Q₂.ingress (actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a)
    (actualKoszulCohsFirstDrinfeldFoldLift31 Q₁) (actualKoszulCohsSecondDrinfeldFoldLift_source31 s Q₁ Q₂ a)

#print axioms actualKoszulCohsSecondDrinfeldHZeroIngress31
#print axioms actualKoszulCohsSecondDrinfeldFoldHZero31
#print axioms actualKoszulCohsSecondDrinfeldFoldPreHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
