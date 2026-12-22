import HigherReconstruction.DiagonalBRTVOriginalClosedIngressPrecomp31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulProjectiveRawHZeroSquare31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31

/-! Expose the small closed target before applying abstract right
pasting. The factory is the actual projective lookup in the full
K-table, then the actual Hom-up, not a new quotient functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTableHZeroUp31 strictConeFunctorHZero31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4700

def nativeAllKoszulProjectiveRawTarget31 (F : P k I) :
    actualKoszulFiniteProjectiveObj31 F ⥤ Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) :=
  Table.originalClosedIngressPrecomp31 (actualKoszulCohsTable31 F) (actualKoszulCohsStrictInclusion31 F) id
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)

def nativeAllKoszulProjectiveRawTargetFac31 (F : P k I) :
    nativeAllKoszulProjectiveRawTarget31 F ⋙ liftTableHZeroUp31 (actualKoszulCohsTable31 F) ≅
      actualKoszulCohsStrictInclusion31 F ⋙ nativeAllKoszulFullRawLiftedHZero31 F := by
  let p := actualKoszulCohsStrictInclusion31 F
  let j := liftTableHZeroUp31 (actualKoszulCohsTable31 F)
  let e : nativeAllKoszulProjectiveRawTarget31 F = p ⋙ nativeAllKoszulFullRawHZero31 F :=
    Table.originalClosedIngressPrecomp_eq31 (actualKoszulCohsTable31 F) p id
      (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
      (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
  exact Functor.isoWhiskerRight (eqToIso e) j ≪≫ Functor.associator p (nativeAllKoszulFullRawHZero31 F) j

def nativeAllKoszulProjectiveRawPublishedSquare31 (F : P k I) :
    actualKoszulCohsStrictToHZero31 F ⋙ (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F) ⋙
      strictConeFunctorHZero31 (nativeAllKoszulProjectiveIngress31 (F:=F))) ≅
        actualKoszulCohsStrictInclusion31 F ⋙ nativeAllKoszulFullRawLiftedHZero31 F := by
  let e : actualKoszulCohsStrictToHZero31 F ⋙ (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F) ⋙
      strictConeFunctorHZero31 (nativeAllKoszulProjectiveIngress31 (F:=F))) ≅
        nativeAllKoszulProjectiveRawTarget31 F ⋙ liftTableHZeroUp31 (actualKoszulCohsTable31 F) :=
    nativeAllKoszulProjectiveRawHZeroSquare31 (F:=F)
  exact e ≪≫ nativeAllKoszulProjectiveRawTargetFac31 F

#print axioms nativeAllKoszulProjectiveRawTarget31
#print axioms nativeAllKoszulProjectiveRawTargetFac31
#print axioms nativeAllKoszulProjectiveRawPublishedSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
