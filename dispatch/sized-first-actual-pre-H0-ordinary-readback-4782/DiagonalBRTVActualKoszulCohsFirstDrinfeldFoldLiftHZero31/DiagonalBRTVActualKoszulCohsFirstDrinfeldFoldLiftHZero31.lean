import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLift31

/-! H⁰ of the genuinely sized first strict dg Fold reads back
to the original finite MF. Both label and morphism identifications
come from the literal Hom lifts, not from a change of the model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

open TableHomLift31 (liftTableHZeroUp31 liftTableHZeroDown31 liftTableHZeroUpDown31
  strictConeHomLift31 strictConeFunctorHZero31 strictConeHomLiftHZeroIso31)

private abbrev firstLiteralTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg

variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

def actualKoszulCohsFirstDrinfeldLiftIngressHZero31 :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ Table.OriginalHZeroObj31 Q.dg :=
  liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F) ⋙ strictConeFunctorHZero31 Q.ingress

def actualKoszulCohsFirstDrinfeldFoldLiftHZero31 :
    Table.OriginalHZeroObj31 Q.dg ⥤ Table.OriginalHZeroObj31 (firstLiteralTable31 F) :=
  strictConeFunctorHZero31 (actualKoszulCohsFirstDrinfeldFoldLift31 Q) ⋙ liftTableHZeroDown31 (firstLiteralTable31 F)

def actualKoszulCohsFirstDrinfeldFoldLiftPreHZero31 :
    actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q ⋙ actualKoszulCohsFirstDrinfeldFoldLiftHZero31 Q ≅
      actualCohsFoldLiteralHZeroFunctor31 F := by
  let u := liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F)
  let j := strictConeFunctorHZero31 Q.ingress
  let g := strictConeFunctorHZero31 (actualKoszulCohsFirstDrinfeldFoldLift31 Q)
  let D := liftTableHZeroDown31 (firstLiteralTable31 F)
  let U := liftTableHZeroUp31 (firstLiteralTable31 F)
  let H := actualKoszulCohsFoldConeFunctor31 F
  let h := strictConeFunctorHZero31 (strictConeHomLift31 H)
  let v := strictConeFunctorHZero31 H
  have e : j ⋙ g ≅ h :=
    Table.strictConeFunctorHZeroCompIso31 Q.ingress (actualKoszulCohsFirstDrinfeldFoldLift31 Q)
      (strictConeHomLift31 H) (actualKoszulCohsFirstDrinfeldFoldLift_source31 Q)
  have b : u ⋙ h ≅ v ⋙ U := strictConeHomLiftHZeroIso31 H
  change (u ⋙ j) ⋙ (g ⋙ D) ≅ v
  exact (Functor.associator (u ⋙ j) g D).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator u j g) D ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft u e) D ≪≫
    Functor.isoWhiskerRight b D ≪≫ Functor.associator v U D ≪≫
    Functor.isoWhiskerLeft v (liftTableHZeroUpDown31 (firstLiteralTable31 F)) ≪≫ Functor.rightUnitor v

#print axioms actualKoszulCohsFirstDrinfeldLiftIngressHZero31
#print axioms actualKoszulCohsFirstDrinfeldFoldLiftHZero31
#print axioms actualKoszulCohsFirstDrinfeldFoldLiftPreHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
