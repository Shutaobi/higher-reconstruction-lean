import D5ActualPublishedClosedFibreWindowFreeSectionsEquiv
import D5ActualMeetEndInsideSeparated

/-! For the actual free product on one original fibre face, its
sections on V restrict injectively to V∩W. This uses the native
meet section restriction in each actual product projection. -/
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
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n

theorem nativeD5OriginalKappaWindowFree_restrictToMeet_injective
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens) :
    Function.Injective (fun x : chartSections V Pκ =>
      nativeActualSectionsRestriction V (V ⊓ Wκ) inf_le_left Pκ x) := by
  let X := Xκ
  let P : X.Modules := Pκ
  let C : X.Modules := nativeActualMeetCoefficientSheaf Wκ Oκ
  let Z := V ⊓ Wκ
  let h : Z ≤ V := inf_le_left
  let f : op V ⟶ op Z := (homOfLE h).op
  let rP := nativeActualSectionsRestriction V Z h P
  let rC := nativeActualSectionsRestriction V Z h C
  let v := nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n V
  intro x y hxy
  apply v.injective
  funext j
  let π : P ⟶ C := Limits.Pi.π Fκ j
  let τ : P.val.presheaf ⟶ C.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map π.val
  have read (z : chartSections V P) :
      π.val.app (op Z) (rP z) = rC (π.val.app (op V) z) :=
    congrArg (fun p : P.val.presheaf.obj (op V) ⟶ C.val.presheaf.obj (op Z) => p z)
      (τ.naturality f)
  have hr :
      rC (π.val.app (op V) x) = rC (π.val.app (op V) y) :=
    (read x).symm.trans
      ((congrArg (fun z : chartSections Z P => π.val.app (op Z) z) hxy).trans (read y))
  have hj : π.val.app (op V) x = π.val.app (op V) y :=
    nativeActualMeetRestrictToMeet_injective Wκ V Oκ hr
  exact (nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n V x j).trans
    (hj.trans (nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n V y j).symm)

#print axioms nativeD5OriginalKappaWindowFree_restrictToMeet_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
