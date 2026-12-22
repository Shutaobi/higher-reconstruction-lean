import HigherReconstruction.DiagonalBRTVNativeShiftDerivedMapFac31
import HigherReconstruction.DiagonalBRTVNativeShiftRoofClassJoin31
import HigherReconstruction.DiagonalBRTVNativeShiftedRawConnectingRoof31

/-! Apply first-derived shift functoriality to the same displayed v,w
roof, then use its literal shifted quasi leg to identify the arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeShiftedRawConnectingRoof_eq_functorial31 {X Y Z : BoundedCoh R}
    (v : X ⟶ Y) (w : X ⟶ Z) (d : (qAc R).obj Y ⟶ (qAc R).obj Z)
    (r : ℤ) (hv : (quasiIso R) v) (hd : (qAc R).map v ≫ d = (qAc R).map w) :
    (nativeShiftDerivedObjIso31 r Y).inv ≫ (nativeShiftDerivedFunctor31 R r).map d ≫
      (nativeShiftDerivedObjIso31 r Z).hom =
        actualNativeShiftedRawConnectingRoof31 v w r hv :=
  actualNativeShiftRoofClassJoin31 (nativeShiftDerivedFunctor31 R r)
    (nativeShiftDerivedObjIso31 r X) (nativeShiftDerivedObjIso31 r Y)
    (nativeShiftDerivedObjIso31 r Z) ((qAc R).map v) d ((qAc R).map w)
    (actualNativeShiftedRawConnectingQuasiIso31 v r hv)
    ((qAc R).map ((nativeShiftBoundedFunctor31 R r).map w))
    (actualNativeShiftedRawConnectingRoof31 v w r hv)
    (actualNativeShiftDerivedMap_naturality31 r v) (actualNativeShiftDerivedMap_naturality31 r w)
    hd (actualNativeShiftedRawConnectingRoof_read31 v w r hv)

theorem actualNativeShiftedRawConnectingRoof_postIso_eq_functorial31 {X Y Z : BoundedCoh R}
    (v : X ⟶ Y) (w : X ⟶ Z) (d : (qAc R).obj Y ⟶ (qAc R).obj Z)
    (r : ℤ) (hv : (quasiIso R) v) (hd : (qAc R).map v ≫ d = (qAc R).map w)
    {Z' : FirstDerived R} (e : (qAc R).obj (nativeShift31 Z r) ≅ Z') :
    actualNativeShiftedRawConnectingRoof31 v w r hv ≫ e.hom =
      (nativeShiftDerivedObjIso31 r Y).inv ≫ (nativeShiftDerivedFunctor31 R r).map d ≫
        (nativeShiftDerivedObjIso31 r Z ≪≫ e).hom := by
  change actualNativeShiftedRawConnectingRoof31 v w r hv ≫ e.hom =
    (nativeShiftDerivedObjIso31 r Y).inv ≫ (nativeShiftDerivedFunctor31 R r).map d ≫
      ((nativeShiftDerivedObjIso31 r Z).hom ≫ e.hom)
  rw [← actualNativeShiftedRawConnectingRoof_eq_functorial31 v w d r hv hd]
  simp only [CategoryTheory.Category.assoc]

#print axioms actualNativeShiftedRawConnectingRoof_eq_functorial31
#print axioms actualNativeShiftedRawConnectingRoof_postIso_eq_functorial31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
