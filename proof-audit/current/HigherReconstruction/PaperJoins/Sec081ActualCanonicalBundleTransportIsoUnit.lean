import D5ActualBundleTransportRoundtripIso
import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualBundleTransportRecoverMap
import D5ActualRelativeSectionUnitUniversal

/-! The literal section unit of transport along a scheme isomorphism
is the canonical ordinary pullback of the same old sheaf. Its actual
round-trip module isomorphism gives the unit comparison, and the
reverse transport recovers every module morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open NativeActualRelativeSectionUnit
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{u}}

theorem nativeActualBundleTransportIsoUnit_isCanonical81
    (ε : X ≅ Y) (U : Y.Modules) :
    (nativeActualBundleTransportIsoUnit ε U).IsCanonicalPullbackUnit := by
  intro P
  let F := nativeActualBundleTransportAlongIso ε
  let G := nativeActualBundleTransportAlongIso ε.symm
  let r := nativeActualBundleTransportRoundtripIso ε U
  let J : NativeActualRelativeSectionUnit ε.hom U P ≃
    (U ⟶ nativeActualModuleDirectImage ε.hom P) := actualDirectImageHomEquiv
  have read (f : F.obj U ⟶ P) :
      J ((nativeActualBundleTransportIsoUnit ε U).postcompose f) =
        r.hom ≫ G.map f := by
    rw [show r.hom = (nativeActualBundleTransportIsoUnit ε U).toDirectImageHom from
      nativeActualBundleTransportRoundtripIso_hom ε U]
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  constructor
  · intro f k eq
    apply nativeActualTransportMap_injective ε.symm (F.obj U) P
    apply (cancel_epi r.hom).1
    exact (read f).symm.trans ((congrArg J eq).trans (read k))
  · intro ξ
    let f := nativeActualBundleTransportRecoverMap ε.symm (r.inv ≫ J ξ)
    refine ⟨f,J.injective ?_⟩
    calc
      _ = r.hom ≫ G.map f := read f
      _ = r.hom ≫ (r.inv ≫ J ξ) := congrArg (fun z => r.hom ≫ z)
        (nativeActualBundleTransportRecoverMap_maps_back ε.symm (r.inv ≫ J ξ))
      _ = J ξ := by rw [← Category.assoc, r.hom_inv_id, Category.id_comp]

#print axioms nativeActualBundleTransportIsoUnit_isCanonical81
end HigherReconstruction.D5ActualAffine
end
