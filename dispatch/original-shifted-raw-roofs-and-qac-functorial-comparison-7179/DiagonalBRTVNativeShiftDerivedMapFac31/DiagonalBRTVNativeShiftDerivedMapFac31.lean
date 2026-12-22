import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! Naturality of the very same object comparison used by the original
native first-derived shift. This is read from its actual localization
factorization, not an extra shift-exactness hypothesis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeShift_eqToIsoHom_app31
    {L M : BoundedCoh R ⥤ FirstDerived R} (h : L = M) (A : BoundedCoh R) :
    (eqToIso h).hom.app A =
      (eqToIso (congrArg (fun J : BoundedCoh R ⥤ FirstDerived R => J.obj A) h)).hom := by
  cases h
  rfl

def actualNativeShiftDerivedFacIso31 (R : Type u) [CommRing R] (r : ℤ) :
    qAc R ⋙ nativeShiftDerivedFunctor31 R r ≅ nativeShiftBoundedFunctor31 R r ⋙ qAc R :=
  eqToIso (qAc_lift_fac (nativeShiftBoundedFunctor31 R r ⋙ qAc R) (nativeShiftDerived_inverts31 r))

theorem actualNativeShiftDerivedFacIso_hom_app31 (r : ℤ) (A : BoundedCoh R) :
    (actualNativeShiftDerivedFacIso31 R r).hom.app A =
      (nativeShiftDerivedObjIso31 r A).hom :=
  actualNativeShift_eqToIsoHom_app31
    (qAc_lift_fac (nativeShiftBoundedFunctor31 R r ⋙ qAc R)
      (nativeShiftDerived_inverts31 r)) A

theorem actualNativeShiftDerivedMap_naturality31 (r : ℤ) {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeShiftDerivedFunctor31 R r).map ((qAc R).map f) ≫
      (nativeShiftDerivedObjIso31 r B).hom =
        (nativeShiftDerivedObjIso31 r A).hom ≫
          (qAc R).map ((nativeShiftBoundedFunctor31 R r).map f) := by
  have h := (actualNativeShiftDerivedFacIso31 R r).hom.naturality f
  rw [actualNativeShiftDerivedFacIso_hom_app31 r A, actualNativeShiftDerivedFacIso_hom_app31 r B] at h
  exact h

#print axioms actualNativeShiftDerivedFacIso31
#print axioms actualNativeShiftDerivedFacIso_hom_app31
#print axioms actualNativeShiftDerivedMap_naturality31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
