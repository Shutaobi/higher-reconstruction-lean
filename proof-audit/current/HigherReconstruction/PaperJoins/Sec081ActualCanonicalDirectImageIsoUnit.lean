import D5ActualCechIsoDirectImageUnit
import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualBundleTransportRecoverMap
import D5ActualRelativeSectionUnitUniversal

/-! The literal identity section unit for direct image along a scheme
isomorphism is a canonical ordinary pullback unit. The same transported
module and its actual morphism recovery are used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open NativeActualRelativeSectionUnit
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{u}}

theorem nativeActualModuleDirectImageSectionUnit_iso_isCanonical81
    (ε : X ≅ Y) (T : Y.Modules) :
    (nativeActualModuleDirectImageSectionUnit ε.inv T).IsCanonicalPullbackUnit := by
  intro P
  let J : NativeActualRelativeSectionUnit ε.inv (nativeActualModuleDirectImage ε.inv T) P ≃
    (nativeActualModuleDirectImage ε.inv T ⟶ nativeActualModuleDirectImage ε.inv P) :=
    actualDirectImageHomEquiv
  have read (f : T ⟶ P) :
      J ((nativeActualModuleDirectImageSectionUnit ε.inv T).postcompose f) =
        (nativeActualBundleTransportAlongIso ε).map f := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  constructor
  · intro f k eq
    apply nativeActualTransportMap_injective ε T P
    exact (read f).symm.trans ((congrArg J eq).trans (read k))
  · intro ξ
    let f := nativeActualBundleTransportRecoverMap ε (J ξ)
    refine ⟨f,J.injective ?_⟩
    exact (read f).trans (nativeActualBundleTransportRecoverMap_maps_back ε (J ξ))

#print axioms nativeActualModuleDirectImageSectionUnit_iso_isCanonical81
end HigherReconstruction.D5ActualAffine
end
