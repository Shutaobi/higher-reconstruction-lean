import D5ActualPublishedClosedFibreWindowFreeRestrictIso
import D5ActualPublishedClosedFibreWindowFreeRingCoordinates
import D5ActualPublishedClosedFibreWindowInsideCoordinate
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! On the actual smaller window, the original augmentation into
the face-meet followed by the checked free restriction reads the
source's actual inside coordinates. The redundant V∩V is removed
by the same inside structure isomorphism, not by changing a ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J) (n : ℕ)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Vκ" => publishedClosedFibreFiniteOpen K c i hi J
local notation "Oκ" => nativeStructureModule Xκ
local notation "Pσ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Pτ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi J n
local notation "Fσ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Fτ" => nativeD5OriginalKappaWindowFreeFamily K c i hi J n

theorem nativeD5OriginalKappaWindowFreeRestrict_atFaceCoordinates
    (x : chartSections Vκ Pσ) (j : Fin n) :
    let a := nativeActualMeetCoefficientAugmentationLeg Vκ Pσ
    let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi h n
    nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi J n ((a ≫ ψ.hom).val.app (op Vκ) x) j =
      nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n Vκ
        (actualPublishedKappaFiniteWindow_le K c i hi h) j x := by
  let X := Xκ
  let C : X.Modules := nativeActualMeetCoefficientSheaf Wκ Oκ
  let P : X.Modules := Pσ
  let l := actualPublishedKappaFiniteWindow_le K c i hi h
  let V := Vκ
  let Z := V ⊓ V
  let zV : Z ≤ V := inf_le_left
  let e := nativeActualMeetSectionsInsideEquiv Wκ V l Oκ
  let e' := nativeActualMeetSectionsInsideEquiv Wκ Z (inf_le_right.trans l) Oκ
  let e₀ := nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi J
  let π : P ⟶ C := Limits.Pi.π Fσ j
  let u : chartSections V C := π.val.app (op V) x
  let ρ := nativeActualSectionsRestriction V Z zV C
  let r := nativeActualSectionsRestriction V Z zV Oκ
  let y : chartSections Z P := nativeActualSectionsRestriction V Z zV P x
  let ψ := nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n
  let w : chartSections V Pτ := ψ.val.app (op V) y
  let f : op V ⟶ op Z := (homOfLE zV).op
  let τ : P.val.presheaf ⟶ C.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map π.val
  have hπ : π.val.app (op Z) y = ρ u :=
    congrArg (fun g : P.val.presheaf.obj (op V) ⟶ C.val.presheaf.obj (op Z) => g x)
      (τ.naturality f)
  have hmeet : e'.symm (ρ u) = r (e.symm u) := by
    apply e'.injective
    calc
      _ = ρ u := e'.apply_symm_apply _
      _ = ρ (e (e.symm u)) :=
        (congrArg (fun z : chartSections V C => ρ z) (e.apply_symm_apply u)).symm
      _ = _ := (nativeActualMeetSectionsIncl_natural Wκ V Z zV Oκ (e.symm u)).symm
  have hp :
      (Limits.Pi.π Fτ j).val.app (op V) w = r (e.symm u) :=
    (nativeD5OriginalKappaWindowFreeRestrictHom_reads K c i hi h n V y j).trans
      ((congrArg e'.symm hπ).trans hmeet)
  change nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi J n w j = e.symm u
  calc
    _ = e₀ ((Limits.Pi.π Fτ j).val.app (op V) w) :=
      nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi J n w j
    _ = e₀ (r (e.symm u)) := congrArg e₀ hp
    _ = _ := (nativeActualMeetSectionsInsideEquiv V V le_rfl Oκ).symm_apply_apply (e.symm u)

#print axioms nativeD5OriginalKappaWindowFreeRestrict_atFaceCoordinates
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
