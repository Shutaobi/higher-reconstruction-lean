import D5ActualPublishedClosedFibreSameUSectionProjectorMatrix
import D5ActualPublishedClosedFibreSameOldUFaceRestrict

/-! On the literal finite free section splits of the same old U,
the original fibre transition is inclusions after the actual
tensor restriction after projection. These are exactly the two
idempotent-compressed finite coordinate spaces, not new frames. -/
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
variable {s t : Finset (Fin 6)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Fχ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt

def nativeD5OriginalKappaSameUProjectedFace
    (x : Fin ((Fχ s hs).n) → Bχ (s.image nativeD5SixChartIndex)) :
    Fin ((Fχ t ht).n) → Bχ (t.image nativeD5SixChartIndex) :=
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  (Fχ t ht).inclusion
    (nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U ((Fχ s hs).projection x))

theorem nativeD5OriginalKappaSameUProjectedFace_sourceFixed
    (x : Fin ((Fχ s hs).n) → Bχ (s.image nativeD5SixChartIndex)) :
    nativeD5OriginalKappaSameUProjectedFace K U c i hi pt hs ht h ((Fχ s hs).projector x) =
      nativeD5OriginalKappaSameUProjectedFace K U c i hi pt hs ht h x := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let S := Fχ s hs
  let T := Fχ t ht
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  change T.inclusion (r (S.projection (S.inclusion (S.projection x)))) =
    T.inclusion (r (S.projection x))
  exact congrArg (fun z : Bχ I ⊗[Aχ I] Mχ I => T.inclusion (r z))
    (DFunLike.congr_fun S.split (S.projection x))

theorem nativeD5OriginalKappaSameUProjectedFace_targetFixed
    (x : Fin ((Fχ s hs).n) → Bχ (s.image nativeD5SixChartIndex)) :
    (Fχ t ht).projector (nativeD5OriginalKappaSameUProjectedFace K U c i hi pt hs ht h x) =
      nativeD5OriginalKappaSameUProjectedFace K U c i hi pt hs ht h x := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let S := Fχ s hs
  let T := Fχ t ht
  let y := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U (S.projection x)
  change T.inclusion (T.projection (T.inclusion y)) = T.inclusion y
  exact congrArg T.inclusion (DFunLike.congr_fun T.split y)

#print axioms nativeD5OriginalKappaSameUProjectedFace
#print axioms nativeD5OriginalKappaSameUProjectedFace_sourceFixed
#print axioms nativeD5OriginalKappaSameUProjectedFace_targetFixed
end HigherReconstruction.D5ActualAffine
end
