import D5ActualPublishedClosedFibreWindowFreeSectionsEquiv
import D5ActualMeetEndInsideSeparated

/-! A section of the actual product of the original window structure
modules over V∩W extends to V. Every coordinate is lifted by the
actual inside meet equivalence, not by an extension of functions on
the original structure sheaf outside W. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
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

theorem nativeD5OriginalKappaWindowFree_restrictToMeet_surjective
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens) :
    Function.Surjective (fun x : chartSections V Pκ =>
      nativeActualSectionsRestriction V (V ⊓ Wκ) inf_le_left Pκ x) := by
  let X := Xκ
  let P : X.Modules := Pκ
  let C : X.Modules := Cκ
  let Z := V ⊓ Wκ
  let h : Z ≤ V := inf_le_left
  let f : op V ⟶ op Z := (homOfLE h).op
  let rP := nativeActualSectionsRestriction V Z h P
  let rC := nativeActualSectionsRestriction V Z h C
  let e := nativeActualMeetSectionsInsideEquiv Wκ Z inf_le_right Oκ
  have surj : Function.Surjective rC := by
    intro y
    obtain ⟨x, hx⟩ := e.surjective y
    let x' : chartSections V C := x
    refine ⟨x', ?_⟩
    calc
      rC x' = nativeActualMeetSectionsIncl Wκ Z Oκ x :=
        nativeActualMeetRestrictToMeet_apply Wκ V Oκ x'
      _ = e x := (nativeActualMeetSectionsInsideEquiv_apply Wκ Z inf_le_right Oκ x).symm
      _ = y := hx
  let v := nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n V
  let z := nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n Z
  intro y
  let p (j : Fin n) : chartSections V C := Classical.choose (surj (z y j))
  let x : chartSections V P := v.symm p
  refine ⟨x, z.injective ?_⟩
  funext j
  let π : P ⟶ C := Limits.Pi.π Fκ j
  have hx : π.val.app (op V) x = p j :=
    (nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n V x j).symm.trans
      (congrFun (v.apply_symm_apply p) j)
  change z (rP x) j = z y j
  calc
    _ = π.val.app (op Z) (rP x) :=
      nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n Z (rP x) j
    _ = rC (π.val.app (op V) x) := PresheafOfModules.naturality_apply π.val f x
    _ = rC (p j) := congrArg (fun w : chartSections V C => rC w) hx
    _ = _ := Classical.choose_spec (surj (z y j))

#print axioms nativeD5OriginalKappaWindowFree_restrictToMeet_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
