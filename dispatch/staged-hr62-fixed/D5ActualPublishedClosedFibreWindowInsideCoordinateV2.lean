import D5ActualPublishedClosedFibreWindowFreeSectionsEquiv
import D5ActualMeetSectionsInsideOriginalFace
import D5ActualPublishedClosedFibreSameOldUFaceScalar

/-! Inside a literal nonreduced fibre window, each coordinate of the
actual finite meet product is a structure section. Under an original
face inclusion these coordinates restrict by the actual ring map β. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5))) (n : ℕ)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n

def nativeD5OriginalKappaWindowInsideCoordinate
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (h : V ≤ Wκ) (j : Fin n) : chartSections V Pκ →ₗ[chartRing V] chartSections V Oκ :=
  (nativeActualMeetSectionsInsideEquiv Wκ V h Oκ).symm.toLinearMap.comp
    ((Limits.Pi.π Fκ j).val.app (op V)).hom

theorem nativeD5OriginalKappaWindowInsideCoordinate_ext
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (h : V ≤ Wκ) {x y : chartSections V Pκ}
    (read : ∀ j, nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n V h j x =
      nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n V h j y) : x = y := by
  apply (nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n V).injective
  funext j
  have hj : (Limits.Pi.π Fκ j).val.app (op V) x = (Limits.Pi.π Fκ j).val.app (op V) y :=
    (nativeActualMeetSectionsInsideEquiv Wκ V h Oκ).symm.injective (read j)
  exact (nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n V x j).trans
    (hj.trans (nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n V y j).symm)

theorem nativeD5OriginalKappaWindowInsideCoordinate_face
    {J : Finset (Option (Fin 5))} (h : I ⊆ J) (x : chartSections Wκ Pκ) (j : Fin n) :
    let V := publishedClosedFibreFiniteOpen K c i hi J
    let hV := actualPublishedKappaFiniteWindow_le K c i hi h
    nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n V hV j
        (nativeActualSectionsRestriction Wκ V hV Pκ x) =
      nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
        (nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n Wκ le_rfl j x) := by
  let X := Xκ
  let V := publishedClosedFibreFiniteOpen K c i hi J
  let hV : V ≤ Wκ := actualPublishedKappaFiniteWindow_le K c i hi h
  let P : X.Modules := Pκ
  let C : X.Modules := Cκ
  let π : P ⟶ C := Limits.Pi.π Fκ j
  let f : op Wκ ⟶ op V := (homOfLE hV).op
  let τ : P.val.presheaf ⟶ C.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map π.val
  let eW := nativeActualMeetSectionsInsideEquiv Wκ Wκ le_rfl Oκ
  let eV := nativeActualMeetSectionsInsideEquiv Wκ V hV Oκ
  let rC := nativeActualSectionsRestriction Wκ V hV C
  let rP := nativeActualSectionsRestriction Wκ V hV P
  let y : chartSections Wκ C := π.val.app (op Wκ) x
  have hπ : π.val.app (op V) (rP x) = rC y :=
    congrArg (fun a : P.val.presheaf.obj (op Wκ) ⟶ C.val.presheaf.obj (op V) => a x)
      (τ.naturality f)
  change eV.symm (π.val.app (op V) (rP x)) =
    nativeActualSectionsRestriction Wκ V hV Oκ (eW.symm y)
  apply eV.injective
  calc
    _ = π.val.app (op V) (rP x) := eV.apply_symm_apply _
    _ = rC y := hπ
    _ = rC (eW (eW.symm y)) :=
      (congrArg (fun z : chartSections Wκ Cκ => rC z) (eW.apply_symm_apply y)).symm
    _ = _ := (nativeActualMeetSectionsIncl_natural Wκ Wκ V hV Oκ (eW.symm y)).symm

#print axioms nativeD5OriginalKappaWindowInsideCoordinate
#print axioms nativeD5OriginalKappaWindowInsideCoordinate_ext
#print axioms nativeD5OriginalKappaWindowInsideCoordinate_face
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
