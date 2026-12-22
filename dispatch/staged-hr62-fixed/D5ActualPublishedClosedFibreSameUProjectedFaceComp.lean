import D5ActualPublishedClosedFibreSameUProjectedFace
import D5ActualPublishedClosedFibreSameOldUTensorTransition

/-! Composition of the literal compressed faces of the same chosen
old U uses precisely the checked original tensor transition law.
At s = t its identity on the summand is the fixed projector. -/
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
variable {s t v : Finset (Fin 6)} (hs : s.Nonempty) (ht : t.Nonempty) (hv : v.Nonempty)

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Fχ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt
local notation "pχ" => nativeD5OriginalKappaSameUProjectedFace K U c i hi pt

theorem nativeD5OriginalKappaSameUProjectedFace_self
    (x : Fin ((Fχ s hs).n) → Bχ (s.image nativeD5SixChartIndex)) :
    pχ hs hs (show s ⊆ s from by intro a ha; exact ha) x = (Fχ s hs).projector x := by
  let I := s.image nativeD5SixChartIndex
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  let S := Fχ s hs
  let l : I ⊆ I := by intro a ha; exact ha
  let y := S.projection x
  change S.inclusion (nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U y) =
    S.inclusion y
  exact congrArg S.inclusion (nativeD5OriginalKappaOldUWindowTensorRestrict_self K c i hi U y)

theorem nativeD5OriginalKappaSameUProjectedFace_comp (h : s ⊆ t) (k : t ⊆ v)
    (x : Fin ((Fχ s hs).n) → Bχ (s.image nativeD5SixChartIndex)) :
    pχ ht hv k (pχ hs ht h x) = pχ hs hv (h.trans k) x := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let L := v.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let m : J ⊆ L := Finset.image_subset_image k
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  letI : Algebra (Aχ L) (Bχ L) := nativeD5OriginalKappaWindowAlgebra K c i hi L
  let S := Fχ s hs
  let T := Fχ t ht
  let V := Fχ v hv
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let q := nativeD5OriginalKappaOldUWindowTensorRestrict K m c i hi U
  let w := nativeD5OriginalKappaOldUWindowTensorRestrict K (l.trans m) c i hi U
  let y := S.projection x
  change V.inclusion (q (T.projection (T.inclusion (r y)))) = V.inclusion (w y)
  exact (congrArg (fun z : Bχ J ⊗[Aχ J] Mχ J => V.inclusion (q z))
    (DFunLike.congr_fun T.split (r y))).trans
    (congrArg V.inclusion (nativeD5OriginalKappaOldUWindowTensorRestrict_comp K c i hi U l m y))

#print axioms nativeD5OriginalKappaSameUProjectedFace_self
#print axioms nativeD5OriginalKappaSameUProjectedFace_comp
end HigherReconstruction.D5ActualAffine
end
