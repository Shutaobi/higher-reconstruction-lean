import D5ActualPublishedClosedFibreSameULocalModule
import D5ActualPublishedClosedFibreWindowFreeRestrictIso
import D5ActualPublishedClosedFibreWindowMatrixRestrict
import D5ActualMeetCoefficientFixedSplit
import D5ActualModuleFixedSummandSplitTransport

/-! On the actual smaller fibre face, the original chosen-kernel
sheaf is the native fixed kernel of the entrywise restricted
projector. The square retains its actual inclusion in the restricted
free product and does not change to the smaller face's own rank. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs

def nativeD5OriginalKappaSameULocalFaceProjector (h : s ⊆ t) :
    End (nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ (Fσ).n) :=
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  nativeD5OriginalKappaWindowMatrixEnd K c i hi Iτ (Fσ).n (fun j k => β ((Fσ).scalarMatrix j k))

def nativeD5OriginalKappaSameULocalFaceTransport (h : s ⊆ t) :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let e := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
    let E := nativeD5OriginalKappaSameULocalFaceProjector K U c i hi pt s t hs h
    let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l (Fσ).n
    {f : nativeActualMeetCoefficientSheaf Wτ Lσ ≅ nativeActualModuleFixedSummand E //
      f.hom ≫ nativeActualModuleFixedInclusion E =
        nativeActualMeetCoefficientModuleMap Wτ (nativeActualModuleFixedInclusion e) ≫ ψ.hom} := by
  let X := Xκ
  let F := Fσ
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let Q : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ F.n
  let R : X.Modules := nativeActualMeetCoefficientSheaf Wτ P
  let M : X.Modules := nativeActualMeetCoefficientSheaf Wτ Lσ
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  have he : e ≫ e = e := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let a : M ⟶ R := nativeActualMeetCoefficientModuleMap Wτ (nativeActualModuleFixedInclusion e)
  let b : R ⟶ M := nativeActualMeetCoefficientModuleMap Wτ (nativeActualModuleFixedProjection e he)
  let E : Q ⟶ Q := nativeD5OriginalKappaSameULocalFaceProjector K U c i hi pt s t hs h
  let ψ : R ≅ Q := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l F.n
  have hsplit : a ≫ b = 𝟙 M := nativeActualMeetFixedSummand_split Wτ e he
  have hprojector : b ≫ a = nativeActualMeetCoefficientModuleMap Wτ e :=
    nativeActualMeetFixedSummand_projector Wτ e he
  have comm : (b ≫ a) ≫ ψ.hom = ψ.hom ≫ E :=
    (congrArg (fun f : R ⟶ R => f ≫ ψ.hom) hprojector).trans
      (nativeD5OriginalKappaWindowMatrix_restrict K c i hi l F.n F.scalarMatrix)
  exact nativeActualModuleFixedSummandReframe a b hsplit ψ E comm

#print axioms nativeD5OriginalKappaSameULocalFaceProjector
#print axioms nativeD5OriginalKappaSameULocalFaceTransport
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
