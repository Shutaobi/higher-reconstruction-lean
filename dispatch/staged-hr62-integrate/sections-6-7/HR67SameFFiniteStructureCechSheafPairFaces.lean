import HigherReconstruction.HR67SameFFiniteStructureCechSheafAugmentationComponent
import HigherReconstruction.HR67NativeStructureDirectImageFactorRestriction

/-! The literal degree-one sheaf slot for a pair and its actual
two singleton-to-pair restrictions. The domain and target are the
same open intersections that index the existing signed rows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (q : Intersection (nativeSameFFiniteAffineSize X) 1)

abbrev nativeSameFFiniteStructureCechSheafPairOpen : X.Opens :=
  nativeAtlasFiniteIntersection (nativeSameFFiniteAffineOpen X) q.val

def nativeSameFFiniteStructureCechSheafPairTerm : X.Modules :=
  let V := nativeSameFFiniteStructureCechSheafPairOpen X q
  nativeActualModuleDirectImage V.ι (nativeStructureModule (V : Scheme))

def nativeSameFFiniteStructureCechSheafPairUnit :
    nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafPairTerm X q :=
  let V := nativeSameFFiniteStructureCechSheafPairOpen X q
  (nativeActualRelativeStructureUnit V.ι).toDirectImageHom

variable (i : Face q.val)

theorem nativeSameFFiniteStructureCechSheafFace_le :
    nativeSameFFiniteStructureCechSheafPairOpen X q ≤
      nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i) :=
  nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) (Finset.erase_subset i.val q.val)

def nativeSameFFiniteStructureCechSheafFace :
    nativeSameFFiniteStructureCechSheafZeroTerm X (face q i) ⟶
      nativeSameFFiniteStructureCechSheafPairTerm X q :=
  let A := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i)
  let B := nativeSameFFiniteStructureCechSheafPairOpen X q
  let h := nativeSameFFiniteStructureCechSheafFace_le X q i
  nativeActualStructureDirectImageFactorMap A.ι (X.homOfLE h) B.ι (Scheme.homOfLE_ι X h)

theorem nativeSameFFiniteStructureCechSheafFace_read
    (W : X.Opens) (x : chartSections W (nativeSameFFiniteStructureCechSheafZeroTerm X (face q i))) :
    let A := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i)
    let B := nativeSameFFiniteStructureCechSheafPairOpen X q
    let h := nativeSameFFiniteStructureCechSheafFace_le X q i
    let p := X.homOfLE h
    let w : B.ι ⁻¹ᵁ W = (p ≫ A.ι) ⁻¹ᵁ W :=
      congrArg (fun t : (B : Scheme) ⟶ X => t ⁻¹ᵁ W) (Scheme.homOfLE_ι X h).symm
    ((nativeSameFFiniteStructureCechSheafFace X q i).val.app (op W)).hom x =
      ((B : Scheme).presheaf.map (eqToHom w).op).hom ((p.app (A.ι ⁻¹ᵁ W)).hom x) := by
  let A := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i)
  let B := nativeSameFFiniteStructureCechSheafPairOpen X q
  let h := nativeSameFFiniteStructureCechSheafFace_le X q i
  exact nativeActualStructureDirectImageFactorMap_read A.ι (X.homOfLE h) B.ι
    (Scheme.homOfLE_ι X h) W x

theorem nativeSameFFiniteStructureCechSheafFace_augment :
    nativeSameFFiniteStructureCechSheafAugmentComponent X (face q i) ≫
        nativeSameFFiniteStructureCechSheafFace X q i =
      nativeSameFFiniteStructureCechSheafPairUnit X q := by
  let A := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i)
  let B := nativeSameFFiniteStructureCechSheafPairOpen X q
  let h := nativeSameFFiniteStructureCechSheafFace_le X q i
  exact nativeActualStructureDirectImageFactorMap_augment A.ι (X.homOfLE h) B.ι
    (Scheme.homOfLE_ι X h)

#print axioms nativeSameFFiniteStructureCechSheafFace
#print axioms nativeSameFFiniteStructureCechSheafFace_read
#print axioms nativeSameFFiniteStructureCechSheafFace_augment
end HigherReconstruction.D5ActualAffine
end
