import HigherReconstruction.DiagonalBRTVActualKoszulCohsTable31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31

/-! The genuine full dg inclusion of the original projective Cohs
labels into all bounded strict K-modules. The existing entries are
literally unchanged before and after the Hom-universe lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalTower (Chain)
open TableHomLift31 (liftTable)
universe u
variable {k I : Type u} [Field k] {F : P k I}

def nativeAllKoszulProjectiveIngress31 :
    Table.StrictConeFunctor31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))
      (liftTable (actualKoszulCohsTable31 F)) (fun A => A.val) where
  map _A _B := Chain.id _
  unit _ := rfl
  comp _ _ _ := rfl

theorem nativeAllKoszulProjectiveIngress_apply31
    (A B : actualKoszulFiniteProjectiveObj31 F) (q : ℤ)
    (x : ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).hom A B).X q) :
    ((nativeAllKoszulProjectiveIngress31 (F:=F)).map A B).app q x = x := rfl

#print axioms nativeAllKoszulProjectiveIngress31
#print axioms nativeAllKoszulProjectiveIngress_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
