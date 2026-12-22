import D5ActualSchemeIsoInverseOpen
import D5ActualTransportIsoFrameCoordinates

/-! All subopen restrictions of the actual same local frame are
transported together along the fixed original scheme identification.
The inclusion and projection retain their actual retraction equation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X Y : Scheme.{u}} (ε : X ≅ Y) {T : Y.Modules} {U : Y.Opens} {I : Type v}
variable (F : NativeActualChartFreeRetract T U I)

def nativeActualTransportIsoFreeRetract :
    NativeActualChartFreeRetract ((nativeActualBundleTransportAlongIso ε).obj T) (ε.hom ⁻¹ᵁ U) I := by
  refine {
    inclusion := fun W h => nativeActualTransportFrameInclusion ε F W (nativeActualIso_inverseOpen_le ε h)
    projection := fun W h => nativeActualTransportFrameProjection ε F W (nativeActualIso_inverseOpen_le ε h)
    split := ?_
    readInclusion := ?_
    readProjection := ?_ }
  · intro W h x
    let hU := nativeActualIso_inverseOpen_le ε h
    let E := nativeActualIsoAppRingEquiv ε W
    change F.projection (ε.inv ⁻¹ᵁ W) hU
      (fun k => E (E.symm (F.inclusion (ε.inv ⁻¹ᵁ W) hU x k))) = x
    simpa only [E.apply_symm_apply] using F.split (ε.inv ⁻¹ᵁ W) hU x
  · intro V W hVU hWV x k
    let hV := nativeActualIso_inverseOpen_le ε hVU
    let hY : ε.inv ⁻¹ᵁ W ≤ ε.inv ⁻¹ᵁ V := fun _ hy => hWV hy
    let EV := nativeActualIsoAppRingEquiv ε V
    let EW := nativeActualIsoAppRingEquiv ε W
    let z := F.inclusion (ε.inv ⁻¹ᵁ V) hV x k
    change EW.symm (F.inclusion (ε.inv ⁻¹ᵁ W) (hY.trans hV)
      (nativeActualSectionsRestriction V W hWV ((nativeActualBundleTransportAlongIso ε).obj T) x) k) =
      (X.presheaf.map (homOfLE hWV).op).hom (EV.symm z)
    rw [nativeActualBundleTransportSections_restrict ε T hWV hY]
    apply EW.injective
    rw [EW.apply_symm_apply]
    have hR := nativeActualIsoAppRingEquiv_restrict ε hWV hY (EV.symm z)
    change EW ((X.presheaf.map (homOfLE hWV).op).hom (EV.symm z)) =
      (Y.presheaf.map (homOfLE hY).op).hom (EV (EV.symm z)) at hR
    rw [hR, EV.apply_symm_apply]
    exact F.readInclusion hV hY x k
  · intro V W hVU hWV x
    let hV := nativeActualIso_inverseOpen_le ε hVU
    let hY : ε.inv ⁻¹ᵁ W ≤ ε.inv ⁻¹ᵁ V := fun _ hy => hWV hy
    let EV := nativeActualIsoAppRingEquiv ε V
    let EW := nativeActualIsoAppRingEquiv ε W
    change nativeActualSectionsRestriction V W hWV ((nativeActualBundleTransportAlongIso ε).obj T)
        (F.projection (ε.inv ⁻¹ᵁ V) hV (fun k => EV (x k))) =
      F.projection (ε.inv ⁻¹ᵁ W) (hY.trans hV)
        (fun k => EW ((X.presheaf.map (homOfLE hWV).op).hom (x k)))
    rw [nativeActualBundleTransportSections_restrict ε T hWV hY]
    refine (F.readProjection hV hY (fun k => EV (x k))).trans ?_
    exact congrArg (fun a => F.projection (ε.inv ⁻¹ᵁ W) (hY.trans hV) a)
      (funext (fun k => (nativeActualIsoAppRingEquiv_restrict ε hWV hY (x k)).symm))

#print axioms nativeActualTransportIsoFreeRetract
end HigherReconstruction.D5ActualAffine
end
