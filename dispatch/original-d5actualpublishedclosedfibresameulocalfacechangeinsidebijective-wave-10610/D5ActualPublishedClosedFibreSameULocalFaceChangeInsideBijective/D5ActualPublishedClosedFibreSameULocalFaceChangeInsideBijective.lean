import D5ActualPublishedClosedFibreSameULocalFaceChangeHom
import D5ActualMeetSectionsInsideOriginalFace

/-! The actual transition for one old U is an isomorphism on every
subopen of the smaller, literal fibre face. This is the real meet
augmentation and the verified change of rank, not an assumed
overlap equivalence or an alternate glued module. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht
local notation "gκ" => nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h

theorem nativeD5OriginalKappaSameULocalFaceChange_app_bijective_inside
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens) (hV : V ≤ Wτ) :
    Function.Bijective (fun x : chartSections V Lσ => (gκ).val.app (op V) x) := by
  let X := Xκ
  let L : X.Modules := Lσ
  let N : X.Modules := Lτ
  let C : X.Modules := nativeActualMeetCoefficientSheaf Wτ L
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf (op V)
  let Ψ : C ≅ N := nativeD5OriginalKappaSameULocalFaceIso K U c i hi pt s t hs ht h
  let ϕ := E.mapIso Ψ
  let α := nativeActualMeetSectionsInsideEquiv Wτ V hV L
  let f : chartSections V C → chartSections V N := fun x => ϕ.hom x
  let b : chartSections V N → chartSections V C := fun x => ϕ.inv x
  have left : Function.LeftInverse b f := fun x =>
    congrArg (fun e : E.obj C ⟶ E.obj C => e x) ϕ.hom_inv_id
  have right : Function.RightInverse b f := fun x =>
    congrArg (fun e : E.obj N ⟶ E.obj N => e x) ϕ.inv_hom_id
  change Function.Bijective (fun x : chartSections V L => f (α x))
  exact Function.Bijective.comp ⟨left.injective, right.surjective⟩ α.bijective

#print axioms nativeD5OriginalKappaSameULocalFaceChange_app_bijective_inside
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
