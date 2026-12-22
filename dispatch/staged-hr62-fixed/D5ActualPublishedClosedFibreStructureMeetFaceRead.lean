import D5ActualOriginalCechCoefficientFace
import D5ActualPublishedClosedFibreSameOldUFaceScalar
import D5ActualPublishedClosedFibreWindowFreeRingCoordinates

/-! The actual fibre structure meet face is the original scalar
map after the two genuine inside identifications. Both the local
inside and normalized top reads are from the literal open diagram. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Vκ" => publishedClosedFibreFiniteOpen K c i hi J
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cσ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Cτ" => nativeActualMeetCoefficientSheaf Vκ Oκ
local notation "lκ" => actualPublishedKappaFiniteWindow_le K c i hi h
local notation "fκ" => nativeActualMeetCoefficientFace lκ Oκ

theorem nativeD5OriginalKappaStructureMeetFace_inside
    (Z : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hZ : Z ≤ Vκ) (x : chartSections Z Cσ) :
    (nativeActualMeetSectionsInsideEquiv Vκ Z hZ Oκ).symm ((fκ).val.app (op Z) x) =
      (nativeActualMeetSectionsInsideEquiv Wκ Z (hZ.trans lκ) Oκ).symm x := by
  let X := Xκ
  let T : X.Modules := Oκ
  let r : Cσ ⟶ Cτ := fκ
  let eW := nativeActualMeetSectionsInsideEquiv Wκ Z (hZ.trans lκ) T
  let eV := nativeActualMeetSectionsInsideEquiv Vκ Z hZ T
  let F := T.val.presheaf
  let a : op Z ⟶ op (Z ⊓ Wκ) := (homOfLE (inf_le_left : Z ⊓ Wκ ≤ Z)).op
  let b : op Z ⟶ op (Z ⊓ Vκ) := (homOfLE (inf_le_left : Z ⊓ Vκ ≤ Z)).op
  let m : op (Z ⊓ Wκ) ⟶ op (Z ⊓ Vκ) := (nativeActualMeetFaceArrow lκ Z).op
  have comp : a ≫ m = b := Subsingleton.elim _ _
  have restrict (y : chartSections Z T) : r.val.app (op Z) (eW y) = eV y := by
    change F.map m (F.map a y) = F.map b y
    calc
      _ = F.map (a ≫ m) y :=
        (congrArg (fun f : F.obj (op Z) ⟶ F.obj (op (Z ⊓ Vκ)) => f y) (F.map_comp a m)).symm
      _ = _ := congrArg (fun f : op Z ⟶ op (Z ⊓ Vκ) => F.map f y) comp
  let y := eW.symm x
  change eV.symm (r.val.app (op Z) x) = y
  calc
    _ = eV.symm (r.val.app (op Z) (eW y)) :=
      congrArg (fun z : chartSections Z Cσ => eV.symm (r.val.app (op Z) z))
        (eW.apply_symm_apply x).symm
    _ = eV.symm (eV y) := congrArg eV.symm (restrict y)
    _ = _ := eV.symm_apply_apply y

theorem nativeD5OriginalKappaStructureMeetFace_top (x : chartSections Wκ Cσ) :
    nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi J
        ((fκ).val.app (op Vκ) (nativeActualSectionsRestriction Wκ Vκ lκ Cσ x)) =
      nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
        (nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I x) := by
  let eW := nativeActualMeetSectionsInsideEquiv Wκ Wκ le_rfl Oκ
  let eV := nativeActualMeetSectionsInsideEquiv Wκ Vκ lκ Oκ
  let r := nativeActualSectionsRestriction Wκ Vκ lκ Cσ
  let y := eW.symm x
  have hr : eV.symm (r x) = nativeActualSectionsRestriction Wκ Vκ lκ Oκ y := by
    apply eV.injective
    calc
      _ = r x := eV.apply_symm_apply _
      _ = r (eW y) := (congrArg (fun z : chartSections Wκ Cσ => r z) (eW.apply_symm_apply x)).symm
      _ = _ := (nativeActualMeetSectionsIncl_natural Wκ Wκ Vκ lκ Oκ y).symm
  exact (nativeD5OriginalKappaStructureMeetFace_inside K c i hi h Vκ le_rfl (r x)).trans hr

#print axioms nativeD5OriginalKappaStructureMeetFace_inside
#print axioms nativeD5OriginalKappaStructureMeetFace_top
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
