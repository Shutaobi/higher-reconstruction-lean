import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHomotopyEquiv31
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31

/-! Exact ordinary factor into the already chosen all-bounded K first
localization, on the literal Hom-lifted source of the common dg quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftTableHZeroEquivalence31)
universe u
variable {k I : Type u} [Field k] (F : P k I)
local notation "L" => actualKoszulCohsTable31 F

def nativeAllKoszulLiftHZeroHomotopyEquiv31 :
    Table.OriginalHZeroObj31 (liftTable (L)) ≌ NativeKoszulHomotopyCat31 F :=
  (liftTableHZeroEquivalence31 (L)).symm.trans (nativeAllKoszulRawHomotopyEquiv31 F)

def nativeAllKoszulLiftHZeroHomotopyFac31 :
    nativeAllKoszulFullRawLiftedHZero31 F ⋙ (nativeAllKoszulLiftHZeroHomotopyEquiv31 F).functor ≅
      nativeKoszulHomotopyProjection31 F :=
  let V := liftTableHZeroEquivalence31 (L)
  let E := nativeAllKoszulRawHomotopyEquiv31 F
  let U := nativeAllKoszulFullRawHZero31 F
  Functor.associator U V.functor (V.inverse ⋙ E.functor) ≪≫
    Functor.isoWhiskerLeft U ((Functor.associator V.functor V.inverse E.functor).symm ≪≫
      Functor.isoWhiskerRight V.unitIso.symm E.functor ≪≫ Functor.leftUnitor E.functor) ≪≫
    nativeAllKoszulRawToHomotopyFac31 F

def nativeAllKoszulLiftHZeroToFirst31 :
    Table.OriginalHZeroObj31 (liftTable (L)) ⥤ derived31 F :=
  (nativeAllKoszulLiftHZeroHomotopyEquiv31 F).functor ⋙ nativeKoszulHomotopyToDerived31 F

def nativeAllKoszulLiftHZeroFirstFac31 :
    nativeAllKoszulFullRawLiftedHZero31 F ⋙ nativeAllKoszulLiftHZeroToFirst31 F ≅ q31 F :=
  (Functor.associator (nativeAllKoszulFullRawLiftedHZero31 F)
    (nativeAllKoszulLiftHZeroHomotopyEquiv31 F).functor (nativeKoszulHomotopyToDerived31 F)).symm ≪≫
  Functor.isoWhiskerRight (nativeAllKoszulLiftHZeroHomotopyFac31 F) (nativeKoszulHomotopyToDerived31 F) ≪≫
  eqToIso (nativeKoszulHomotopyToDerived_fac31 F)

#print axioms nativeAllKoszulLiftHZeroHomotopyEquiv31
#print axioms nativeAllKoszulLiftHZeroHomotopyFac31
#print axioms nativeAllKoszulLiftHZeroFirstFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
