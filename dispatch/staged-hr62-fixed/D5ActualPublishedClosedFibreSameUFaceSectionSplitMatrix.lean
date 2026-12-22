import D5ActualPublishedClosedFibreSameUFaceSectionSplit

/-! The actual split lifted from the source has precisely the
entrywise original β of the original projector, including each
original basis column. This is the projector used in the native
kernel face-transport, not a replacement coordinate choice. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Fχ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt

theorem nativeD5OriginalKappaSameUFaceSectionSplit_matrix
    (j k : Fin ((Fχ s hs).n)) :
    let I := s.image nativeD5SixChartIndex
    let J := t.image nativeD5SixChartIndex
    let l : I ⊆ J := Finset.image_subset_image h
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    (nativeD5OriginalKappaSameUFaceSectionSplit K U c i hi pt hs h).scalarMatrix j k =
      nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi ((Fχ s hs).scalarMatrix j k) := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let B := Bχ I
  let D := Bχ J
  letI : Algebra (Aχ I) B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) D := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let S := Fχ s hs
  let L := nativeD5OriginalKappaSameUFaceSectionSplit K U c i hi pt hs h
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  let x : Fin S.n → B := Pi.single k 1
  let y : Fin S.n → D := Pi.single k 1
  let N := D ⊗[Aχ J] Mχ J
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let a := nativeD5OriginalKappaSameUFaceInclusionLift K U c i hi pt hs h
  have hunit : (fun z => β (x z)) = y := by
    funext z
    change β ((Pi.single k (1 : B) : Fin S.n → B) z) =
      (Pi.single k (1 : D) : Fin S.n → D) z
    by_cases hz : z = k
    · subst z
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne hz, map_zero]
  have hp : L.projection y = r (S.projection x) :=
    (congrArg (fun z : Fin S.n → D => L.projection z) hunit).symm.trans
      (nativeD5OriginalKappaSameUFaceProjectionLift_reads K U c i hi pt hs h x)
  change L.scalarMatrix j k = β (S.scalarMatrix j k)
  calc
    _ = a.val (L.projection y) j := L.scalarMatrix_col j k
    _ = a.val (r (S.projection x)) j := congrArg (fun z : N => a.val z j) hp
    _ = β (S.projector x j) := congrFun (a.property (S.projection x)) j
    _ = _ := congrArg β (S.scalarMatrix_col j k).symm

#print axioms nativeD5OriginalKappaSameUFaceSectionSplit_matrix
end HigherReconstruction.D5ActualAffine
end
