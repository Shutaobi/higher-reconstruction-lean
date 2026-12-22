import D5ActualPublishedClosedFibreSameULocalFaceChangeHom
import D5ActualPublishedClosedFibreWindowFreeRestrictSelf
import D5ActualPublishedClosedFibreSameOldUTensorTransition

/-! The actual sheaf-level same-U transition on an original face
to itself is the identity. This uses the genuine kernel inclusion,
the literal self restriction of the free meet, and the original
same-U scalar/tensor self reads, independently of the general
comparison on global sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Aσ" => NativeD5OriginalKappaOldWindowRing K Iσ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi Iσ
local notation "Mσ" => NativeD5OriginalKappaOldWindowUSections K U Iσ
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs

theorem nativeD5OriginalKappaSameULocalFaceChange_self :
    let h : s ⊆ s := by intro a ha; exact ha
    nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s s hs hs h = 𝟙 Lσ := by
  let X := Xκ
  let h : s ⊆ s := by intro a ha; exact ha
  let l : Iσ ⊆ Iσ := Finset.image_subset_image h
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let S := nativeD5OriginalKappaSameUFaceSectionSplit K U c i hi pt hs h
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let L : X.Modules := Lσ
  let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l F.n
  let α := nativeActualMeetCoefficientAugmentationLeg Wσ P
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  let a : P ⟶ P := nativeD5OriginalKappaSameULocalFaceRectangularHom K U c i hi pt s s hs hs h
  let j : L ⟶ P := nativeActualModuleFixedInclusion e
  let g : L ⟶ L := nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s s hs hs h
  let β : Bσ →+* Bσ := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  have hp (x : Fin F.n → Bσ) : S.projection x = F.projection x := by
    have hβ : (fun k => β (x k)) = x :=
      funext fun k => nativeD5OriginalKappaFibreWindowRingRestrict_self K c i hi (x k)
    have hread : S.projection (fun k => β (x k)) = r (F.projection x) :=
      nativeD5OriginalKappaSameUFaceProjectionLift_reads K U c i hi pt hs h x
    exact (congrArg (fun w : Fin F.n → Bσ => S.projection w) hβ).symm.trans
      (hread.trans (nativeD5OriginalKappaOldUWindowTensorRestrict_self K c i hi U (F.projection x)))
  have hmatrix : S.rectTo F = F.scalarMatrix := by
    funext u v
    change F.inclusion (S.projection (Pi.single v 1)) u = F.scalarMatrix u v
    exact (congrArg (fun y : Bσ ⊗[Aσ] Mσ => F.inclusion y u) (hp (Pi.single v 1))).trans
      (F.scalarMatrix_col u v).symm
  have ha : a = e :=
    (congrArg (fun E : Fin F.n → Fin F.n → Bσ =>
      nativeD5OriginalKappaWindowRectangularHom K c i hi Iσ E) hmatrix).trans
      (nativeD5OriginalKappaWindowRectangularHom_square K c i hi Iσ F.scalarMatrix)
  have htop : α ≫ ψ.hom = 𝟙 P := nativeD5OriginalKappaWindowFreeRestrict_self K c i hi Iσ F.n
  have hin : g ≫ j = j ≫ (α ≫ ψ.hom) ≫ a :=
    nativeD5OriginalKappaSameULocalFaceChangeHom_inclusion K U c i hi pt s s hs hs h
  have hj : j ≫ e = j := nativeActualModuleFixedInclusion_reads e
  letI : Mono j := show Mono (kernel.ι ((𝟙 P : P ⟶ P) - e)) from inferInstance
  change g = 𝟙 L
  apply (cancel_mono j).mp
  calc
    _ = j ≫ (α ≫ ψ.hom) ≫ a := hin
    _ = _ := by simp only [htop, ha, Category.id_comp, hj]

#print axioms nativeD5OriginalKappaSameULocalFaceChange_self
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
