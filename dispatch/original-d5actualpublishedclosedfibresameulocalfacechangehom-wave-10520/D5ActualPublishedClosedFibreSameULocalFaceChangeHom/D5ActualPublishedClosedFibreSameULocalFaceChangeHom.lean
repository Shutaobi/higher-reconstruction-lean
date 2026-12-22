import D5ActualPublishedClosedFibreSameULocalFaceRankIso
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! The actual fibre-face transition on the original same-U kernel
is the native augmentation followed by its different-rank iso.
Its genuine inclusion is still read by the original smaller-face
free restriction and the exact rectangular coefficient map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "Fτ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt t ht
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht
local notation "eσ" => nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
local notation "eτ" => nativeD5OriginalKappaSameULocalProjector K U c i hi pt t ht
local notation "Eσ" => nativeD5OriginalKappaSameULocalFaceProjector K U c i hi pt s t hs h

def nativeD5OriginalKappaSameULocalFaceChangeHom : Lσ ⟶ Lτ :=
  nativeActualMeetCoefficientAugmentationLeg Wτ Lσ ≫
    (nativeD5OriginalKappaSameULocalFaceIso K U c i hi pt s t hs ht h).hom

theorem nativeD5OriginalKappaSameULocalFaceChangeHom_inclusion :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let P := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ (Fσ).n
    let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l (Fσ).n
    let a := nativeD5OriginalKappaSameULocalFaceRectangularHom K U c i hi pt s t hs ht h
    nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h ≫
      nativeActualModuleFixedInclusion eτ =
      nativeActualModuleFixedInclusion eσ ≫ (nativeActualMeetCoefficientAugmentationLeg Wτ P ≫ ψ.hom) ≫ a := by
  let X := Xκ
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ (Fσ).n
  let Q : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ (Fτ).n
  let L : X.Modules := Lσ
  let M : X.Modules := nativeActualMeetCoefficientSheaf Wτ L
  let R : X.Modules := nativeActualMeetCoefficientSheaf Wτ P
  let T : X.Modules := nativeActualModuleFixedSummand Eσ
  let iσ : L ⟶ P := nativeActualModuleFixedInclusion eσ
  let iτ : Lτ ⟶ Q := nativeActualModuleFixedInclusion eτ
  let iR : T ⟶ nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ (Fσ).n :=
    nativeActualModuleFixedInclusion Eσ
  let α : L ⟶ M := nativeActualMeetCoefficientAugmentationLeg Wτ L
  let αP : P ⟶ R := nativeActualMeetCoefficientAugmentationLeg Wτ P
  let m : M ⟶ R := nativeActualMeetCoefficientModuleMap Wτ iσ
  let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l (Fσ).n
  let a := nativeD5OriginalKappaSameULocalFaceRectangularHom K U c i hi pt s t hs ht h
  let f := nativeD5OriginalKappaSameULocalFaceTransport K U c i hi pt s t hs h
  let g := nativeD5OriginalKappaSameULocalFaceRankIso K U c i hi pt s t hs ht h
  have haug : α ≫ m = iσ ≫ αP := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    let η : V ⟶ op (V.unop ⊓ Wτ) :=
      (homOfLE (inf_le_left : V.unop ⊓ Wτ ≤ V.unop)).op
    exact PresheafOfModules.naturality_apply iσ.val η x
  change (α ≫ (f.val.hom ≫ g.val.hom)) ≫ iτ = iσ ≫ (αP ≫ ψ.hom) ≫ a
  calc
    _ = α ≫ f.val.hom ≫ (g.val.hom ≫ iτ) := by simp only [Category.assoc]
    _ = α ≫ f.val.hom ≫ (iR ≫ a) :=
      congrArg (fun k : T ⟶ Q => α ≫ f.val.hom ≫ k) g.property
    _ = α ≫ (f.val.hom ≫ iR) ≫ a := by simp only [Category.assoc]
    _ = α ≫ (m ≫ ψ.hom) ≫ a :=
      congrArg (fun k : M ⟶ nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ (Fσ).n =>
        α ≫ k ≫ a) f.property
    _ = (α ≫ m) ≫ (ψ.hom ≫ a) := by simp only [Category.assoc]
    _ = (iσ ≫ αP) ≫ (ψ.hom ≫ a) :=
      congrArg (fun k : L ⟶ R => k ≫ (ψ.hom ≫ a)) haug
    _ = _ := by simp only [Category.assoc]

#print axioms nativeD5OriginalKappaSameULocalFaceChangeHom
#print axioms nativeD5OriginalKappaSameULocalFaceChangeHom_inclusion
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
