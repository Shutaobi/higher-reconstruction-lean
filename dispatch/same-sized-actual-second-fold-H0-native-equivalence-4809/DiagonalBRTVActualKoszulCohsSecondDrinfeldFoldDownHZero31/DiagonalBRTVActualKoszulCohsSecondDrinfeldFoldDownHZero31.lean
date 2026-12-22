import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31

/-! Remove the sizing ULift on precisely the same literal MF table.
The real second H⁰ Fold has the original first H⁰ Fold as its strict
ingress readback, not just as a match of object labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open TableHomLift31 (liftTableHZeroDown31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4300

private abbrev secondFoldDownHZeroLiteralTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg

def actualKoszulCohsSecondDrinfeldFoldDownHZero31 (a : Affine F) :
    Table.OriginalHZeroObj31 Q₂.dg ⥤ Table.OriginalHZeroObj31 (secondFoldDownHZeroLiteralTable31 F) :=
  actualKoszulCohsSecondDrinfeldFoldHZero31 s Q₁ Q₂ a ⋙ liftTableHZeroDown31 (secondFoldDownHZeroLiteralTable31 F)

def actualKoszulCohsSecondDrinfeldFoldPreDownHZero31 (a : Affine F) :
    actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙ actualKoszulCohsSecondDrinfeldFoldDownHZero31 s Q₁ Q₂ a ≅
      actualKoszulCohsFirstDrinfeldFoldLiftHZero31 Q₁ := by
  let J := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  let G := actualKoszulCohsSecondDrinfeldFoldHZero31 s Q₁ Q₂ a
  let D := liftTableHZeroDown31 (secondFoldDownHZeroLiteralTable31 F)
  exact (Functor.associator J G D).symm ≪≫
    Functor.isoWhiskerRight (actualKoszulCohsSecondDrinfeldFoldPreHZero31 s Q₁ Q₂ a) D

#print axioms actualKoszulCohsSecondDrinfeldFoldDownHZero31
#print axioms actualKoszulCohsSecondDrinfeldFoldPreDownHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
