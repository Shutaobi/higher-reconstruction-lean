import D5ActualPublishedClosedFibreWindowInsideCoordinate

/-! On two genuine subopens of one original fibre face, the actual
free meet product's coordinates restrict as the same structure
sections. This is the inside version of the original named face
square and permits detection on arbitrary opens inside that face. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (I : Finset (Option (Fin 5))) (n : ℕ)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n

theorem nativeD5OriginalKappaWindowInsideCoordinate_restrict
    (V Z : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hV : V ≤ Wκ) (hZ : Z ≤ V) (x : chartSections V Pκ) (j : Fin n) :
    nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n Z (hZ.trans hV) j
        (nativeActualSectionsRestriction V Z hZ Pκ x) =
      nativeActualSectionsRestriction V Z hZ Oκ
        (nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n V hV j x) := by
  let X := Xκ
  let P : X.Modules := Pκ
  let C : X.Modules := Cκ
  let π : P ⟶ C := Limits.Pi.π Fκ j
  let f : op V ⟶ op Z := (homOfLE hZ).op
  let τ : P.val.presheaf ⟶ C.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map π.val
  let eV := nativeActualMeetSectionsInsideEquiv Wκ V hV Oκ
  let eZ := nativeActualMeetSectionsInsideEquiv Wκ Z (hZ.trans hV) Oκ
  let rC := nativeActualSectionsRestriction V Z hZ C
  let rP := nativeActualSectionsRestriction V Z hZ P
  let y : chartSections V C := π.val.app (op V) x
  have hπ : π.val.app (op Z) (rP x) = rC y :=
    congrArg (fun a : P.val.presheaf.obj (op V) ⟶ C.val.presheaf.obj (op Z) => a x)
      (τ.naturality f)
  change eZ.symm (π.val.app (op Z) (rP x)) = nativeActualSectionsRestriction V Z hZ Oκ (eV.symm y)
  apply eZ.injective
  calc
    _ = π.val.app (op Z) (rP x) := eZ.apply_symm_apply _
    _ = rC y := hπ
    _ = rC (eV (eV.symm y)) :=
      (congrArg (fun z : chartSections V C => rC z) (eV.apply_symm_apply y)).symm
    _ = _ := (nativeActualMeetSectionsIncl_natural Wκ V Z hZ Oκ (eV.symm y)).symm

#print axioms nativeD5OriginalKappaWindowInsideCoordinate_restrict
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
