import HigherReconstruction.HR67SameFFiniteStructureCechSheafGlobalCoordinates
import HigherReconstruction.HR67SameFFiniteStructureCechBaseSheafAugmentation
import HigherReconstruction.HR67SameFOriginalJEAugmentCoverSameRows
import HigherReconstruction.HR67SameFOriginalJEAugmentCoverUnit
import HigherReconstruction.HR67SameFFiniteAffineCechCover

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
variable {X : Scheme.{0}} [CompactSpace X] {R : CommRingCat.{0}}
  (f : X ⟶ Spec R)
local notation "U" => nativeSameFFiniteAffineOpen X
local notation "G" => nativeSameFFiniteCechSheafGlobalCoordinates f

set_option maxHeartbeats 1000000 in
/-- The actual f_* augmentation on base top is the unit of that same
JFCover's original finite section rows, under actual slot coordinates. -/
theorem originalPushedFiniteCoverUnit78 {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (r : R) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    G 0 (((nativeSameFFiniteStructureCechBaseSheafAugmentation f).val.app (op ⊤)).hom
      ((Scheme.ΓSpecIso R).inv.hom r)) =
      (nativeSameFOriginalJEAugmentCover f U e (nativeSameFFiniteAffineOpen_iSup X)).unitSection r := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let C := nativeSameFOriginalJEAugmentCover f U e (nativeSameFFiniteAffineOpen_iSup X)
  change _ = C.unitSection r
  rw [nativeSameFOriginalJEAugmentCover_unit_apply f U e (nativeSameFFiniteAffineOpen_iSup X) r]
  funext q
  rw [nativeSameFFiniteCechSheafGlobalCoordinates_apply]
  let F := nativeSameFActualModuleDirectImageFunctor f
  let t := nativeSameFFiniteStructureCechBaseSheafAugmentation f
  let b := (Scheme.ΓSpecIso R).inv.hom r
  let V := nativeSameFFiniteCechStructureSlotOpen X q.val
  change (nativeSameFFiniteCechStructureSlotTopIso X q.val).hom.hom
    (((F.map (nativeSameFFiniteStructureCechSheafProj X 0 q)).val.app (op ⊤)).hom
      ((t.val.app (op ⊤)).hom b)) = _
  rw [nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_app f q ⊤ b]
  change (nativeSameFFiniteCechStructureSlotTopIso X q.val).hom.hom
    (((V.ι ≫ f).appTop).hom b) = _
  rw [Scheme.comp_appTop]
  change (nativeSameFFiniteCechStructureSlotTopIso X q.val).hom.hom
    ((V.ι.appTop).hom (nativeActualContractionGammaHom f r)) =
      nativeActualSectionsRestriction ⊤ V le_top (nativeStructureModule X)
        (nativeActualContractionGammaHom f r)
  exact nativeSameFFiniteCechStructureSlotTopIso_unit X q.val
    (nativeActualContractionGammaHom f r)

#print axioms originalPushedFiniteCoverUnit78
end HigherReconstruction.D5ActualAffine
end
