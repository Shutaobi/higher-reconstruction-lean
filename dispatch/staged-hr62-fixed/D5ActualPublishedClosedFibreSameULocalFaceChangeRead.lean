import D5ActualPublishedClosedFibreSameULocalFaceChangeHom
import D5ActualPublishedClosedFibreSameULocalModuleSectionEquivRead
import D5ActualPublishedClosedFibreSameUKernelInsideCoordinate
import D5ActualPublishedClosedFibreWindowFreeRestrictAtFaceCoordinates
import D5ActualPublishedClosedFibreWindowRectangularHomRingCoordinate

/-! The native different-rank face morphism reads exactly the
original same-U tensor restriction under the two checked kernel
section descriptions. In particular the comparison does not choose
an unrelated isomorphism over the smaller fibre face. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht

theorem nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original
    (x : chartSections Wσ Lσ) :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let hV := actualPublishedKappaFiniteWindow_le K c i hi l
    let y := nativeActualSectionsRestriction Wσ Wτ hV Lσ x
    let g := nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h
    nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt t ht (g.val.app (op Wτ) y) =
      nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
        (nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs x) := by
  let X := Xκ
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hV := actualPublishedKappaFiniteWindow_le K c i hi l
  let B := Bχ Iσ
  let D := Bχ Iτ
  letI : Algebra (Aχ Iσ) B := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Algebra (Aχ Iτ) D := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  let S := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let T := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt t ht
  let F := nativeD5OriginalKappaSameUFaceSectionSplit K U c i hi pt hs h
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ S.n
  let Q : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ F.n
  let R : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ T.n
  let L : X.Modules := Lσ
  let M : X.Modules := Lτ
  let β : B →+* D := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  let r : (B ⊗[Aχ Iσ] Mχ Iσ) → (D ⊗[Aχ Iτ] Mχ Iτ) :=
    fun z => nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U z
  let iσ : L ⟶ P :=
    nativeActualModuleFixedInclusion (nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs)
  let iτ : M ⟶ R :=
    nativeActualModuleFixedInclusion (nativeD5OriginalKappaSameULocalProjector K U c i hi pt t ht)
  let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l S.n
  let a : Q ⟶ R := nativeD5OriginalKappaSameULocalFaceRectangularHom K U c i hi pt s t hs ht h
  let g : L ⟶ M := nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h
  let y : chartSections Wτ L := nativeActualSectionsRestriction Wσ Wτ hV L x
  let z : chartSections Wτ M := g.val.app (op Wτ) y
  let u : chartSections Wτ P := iσ.val.app (op Wτ) y
  let w : chartSections Wτ Q := (nativeActualMeetCoefficientAugmentationLeg Wτ P ≫ ψ.hom).val.app (op Wτ) u
  let vσ := nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi Iσ S.n
  let v₀ := nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi Iτ F.n
  let vτ := nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi Iτ T.n
  let x₀ : Fin S.n → B := vσ (iσ.val.app (op Wσ) x)
  have hrow : iτ.val.app (op Wτ) z = a.val.app (op Wτ) w :=
    congrArg (fun p : L ⟶ R => p.val.app (op Wτ) y)
      (nativeD5OriginalKappaSameULocalFaceChangeHom_inclusion K U c i hi pt s t hs ht h)
  have hcoord : v₀ w = fun k => β (x₀ k) := by
    funext k
    have old :
        nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k Wσ le_rfl x = x₀ k :=
      (nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi Iσ S.n
        (iσ.val.app (op Wσ) x) k).symm
    calc
      _ = nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k Wτ hV y :=
        nativeD5OriginalKappaWindowFreeRestrict_atFaceCoordinates K c i hi l S.n u k
      _ = β (nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k Wσ le_rfl x) :=
        nativeD5OriginalKappaSameUKernelInsideCoordinate_face K U c i hi pt s hs k l x
      _ = _ := congrArg β old
  have hnew : vτ (iτ.val.app (op Wτ) z) = T.inclusion (F.projection (v₀ w)) := by
    funext j
    calc
      _ = vτ (a.val.app (op Wτ) w) j :=
        congrArg (fun b : chartSections Wτ R => vτ b j) hrow
      _ = ∑ k : Fin F.n, F.rectTo T j k * v₀ w k :=
        nativeD5OriginalKappaWindowRectangularHom_ringCoordinate K c i hi Iτ (F.rectTo T) w j
      _ = _ := F.rectTo_apply T (v₀ w) j
  change nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt t ht z =
    r (nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs x)
  calc
    _ = T.projection (vτ (iτ.val.app (op Wτ) z)) :=
      nativeD5OriginalKappaSameULocalModuleSectionEquiv_reads K U c i hi pt t ht z
    _ = T.projection (T.inclusion (F.projection (v₀ w))) := congrArg T.projection hnew
    _ = F.projection (v₀ w) := DFunLike.congr_fun T.split (F.projection (v₀ w))
    _ = F.projection (fun k => β (x₀ k)) := congrArg F.projection hcoord
    _ = r (S.projection x₀) := nativeD5OriginalKappaSameUFaceProjectionLift_reads K U c i hi pt hs h x₀
    _ = _ :=
      congrArg r (nativeD5OriginalKappaSameULocalModuleSectionEquiv_reads K U c i hi pt s hs x).symm

#print axioms nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
