import D5ActualBundleTransportAlongIso
import D5ActualStructureIsoSectionsAlongIso

/-! The transported structure sheaf is canonically the same structure
module. The component maps are the true apps for the given inverse
scheme isomorphism and their ring inverses; no comparison of bundles
or independent identification of the old free vertex is a hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualBundleStructureIsoAlongIso (ε : X ≅ Y) :
    (nativeActualBundleTransportAlongIso ε).obj (nativeStructureModule Y) ≅ nativeStructureModule X := by
  let E := nativeActualStructureSectionsIsoAlongIso ε
  let f : nativeStructureModule X ⟶ (nativeActualBundleTransportAlongIso ε).obj (nativeStructureModule Y) := by
    refine ⟨PresheafOfModules.homMk E.hom ?_⟩
    intro W r x
    let e := nativeActualIsoAppRingEquiv ε W.unop
    change e (r * x) = e r * e x
    exact e.map_mul _ _
  let g : (nativeActualBundleTransportAlongIso ε).obj (nativeStructureModule Y) ⟶ nativeStructureModule X := by
    refine ⟨PresheafOfModules.homMk E.inv ?_⟩
    intro W r y
    let e := nativeActualIsoAppRingEquiv ε W.unop
    change e.symm (e r * y) = r * e.symm y
    rw [map_mul, e.symm_apply_apply]
  refine ⟨g, f, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    ext W y
    let e := nativeActualIsoAppRingEquiv ε W.unop
    change e (e.symm y) = y
    exact e.apply_symm_apply y
  · apply SheafOfModules.hom_ext
    ext W x
    let e := nativeActualIsoAppRingEquiv ε W.unop
    change e.symm (e x) = x
    exact e.symm_apply_apply x

#print axioms nativeActualBundleStructureIsoAlongIso
end HigherReconstruction.D5ActualAffine
end
