import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The shifted image of the two given raw roof legs, in the same first
localization. Inversion of this particular roof in the second localization
uses only perfectness of the literal shifted right leg, not a functorial
shift on that second quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

def actualNativeShiftedRawConnectingQuasiIso31 {X Y : BoundedCoh R}
    (v : X ⟶ Y) (r : ℤ) (hv : (quasiIso R) v) :
    (qAc R).obj (nativeShift31 X r) ≅ (qAc R).obj (nativeShift31 Y r) := by
  let v' : nativeShift31 X r ⟶ nativeShift31 Y r := (nativeShiftBoundedFunctor31 R r).map v
  have hv' : (quasiIso R) v' :=
    nativeShiftChain31_quasi (A:=X) (B:=Y) (show Chain X.cochain Y.cochain from v) r hv
  letI : IsIso ((qAc R).map v') := qAc_inverts v' hv'
  exact asIso ((qAc R).map v')

def actualNativeShiftedRawConnectingRoof31 {X Y Z : BoundedCoh R}
    (v : X ⟶ Y) (w : X ⟶ Z) (r : ℤ) (hv : (quasiIso R) v) :
    (qAc R).obj (nativeShift31 Y r) ⟶ (qAc R).obj (nativeShift31 Z r) :=
  (actualNativeShiftedRawConnectingQuasiIso31 v r hv).inv ≫
    (qAc R).map ((nativeShiftBoundedFunctor31 R r).map w)

theorem actualNativeShiftedRawConnectingRoof_read31 {X Y Z : BoundedCoh R}
    (v : X ⟶ Y) (w : X ⟶ Z) (r : ℤ) (hv : (quasiIso R) v) :
    (qAc R).map ((nativeShiftBoundedFunctor31 R r).map v) ≫
      actualNativeShiftedRawConnectingRoof31 v w r hv =
        (qAc R).map ((nativeShiftBoundedFunctor31 R r).map w) := by
  change (actualNativeShiftedRawConnectingQuasiIso31 v r hv).hom ≫
    ((actualNativeShiftedRawConnectingQuasiIso31 v r hv).inv ≫
      (qAc R).map ((nativeShiftBoundedFunctor31 R r).map w)) = _
  rw [← CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp]

theorem actualNativeShiftedRawConnectingRoof_postIso_qPerfIsIso31 {X Y Z : BoundedCoh R}
    (v : X ⟶ Y) (w : X ⟶ Z) (r : ℤ) (hv : (quasiIso R) v)
    (hw : (perfectCone31 R) ((nativeShiftBoundedFunctor31 R r).map w))
    {Z' : FirstDerived R} (e : (qAc R).obj (nativeShift31 Z r) ≅ Z') :
    IsIso ((qPerf31 R).map (actualNativeShiftedRawConnectingRoof31 v w r hv ≫ e.hom)) := by
  letI : IsIso ((qPerf31 R).map ((qAc R).map ((nativeShiftBoundedFunctor31 R r).map w))) :=
    qPerf31_inverts_native ((nativeShiftBoundedFunctor31 R r).map w) hw
  change IsIso ((qPerf31 R).map
    (((actualNativeShiftedRawConnectingQuasiIso31 v r hv).inv ≫
      (qAc R).map ((nativeShiftBoundedFunctor31 R r).map w)) ≫ e.hom))
  simp only [CategoryTheory.Functor.map_comp]
  infer_instance

#print axioms actualNativeShiftedRawConnectingQuasiIso31
#print axioms actualNativeShiftedRawConnectingRoof31
#print axioms actualNativeShiftedRawConnectingRoof_read31
#print axioms actualNativeShiftedRawConnectingRoof_postIso_qPerfIsIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
