import HROriginalKMClosedFibreActualComponentNodeReads
import HROriginalKMClosedVLaurentReciprocalLine

/-! The native P¹ torus point 1 lies on both actual affine halves
with coordinate 1. Its two reads agree with the literal ordinary
polynomial evaluations, positive and negative. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K]

private theorem nativeLineAtOne_unit : IsUnit (lineRead (RingHom.id K) (1 : K) (lineX K)) := by
  rw [lineRead_x]
  exact isUnit_one

def nativeLineCommonAtOneRead : LineCommonRing K →+* K :=
  IsLocalization.Away.lift (S := LineCommonRing K) (g := lineRead (RingHom.id K) (1 : K)) (lineX K) (nativeLineAtOne_unit K)

theorem nativeLineCommonAtOneRead_left :
    (nativeLineCommonAtOneRead K).comp (lineCommonRead K) = lineRead (RingHom.id K) (1 : K) := by
  apply RingHom.ext
  intro a
  change IsLocalization.Away.lift (S := LineCommonRing K) (g := lineRead (RingHom.id K) (1 : K))
    (lineX K) (nativeLineAtOne_unit K) (algebraMap (LineAffineRing K) (LineCommonRing K) a) =
    lineRead (RingHom.id K) (1 : K) a
  exact IsLocalization.Away.lift_eq (S := LineCommonRing K) (g := lineRead (RingHom.id K) (1 : K))
    (lineX K) (nativeLineAtOne_unit K) a

private theorem nativeLineCommonAtOneRead_inv :
    nativeLineCommonAtOneRead K (lineCommonInv K) = 1 := by
  have h := congrArg (nativeLineCommonAtOneRead K) (lineCommon_mul_inv K)
  rw [map_mul, map_one] at h
  have hx := DFunLike.congr_fun (nativeLineCommonAtOneRead_left K) (lineX K)
  change nativeLineCommonAtOneRead K (lineCommonRead K (lineX K)) = _ at hx
  rw [lineRead_x] at hx
  rw [hx,one_mul] at h
  exact h

theorem nativeLineCommonAtOneRead_right :
    (nativeLineCommonAtOneRead K).comp (lineOtherRead K) = lineRead (RingHom.id K) (1 : K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change nativeLineCommonAtOneRead K (lineOtherRead K (MvPolynomial.C a)) = _
    rw [lineOtherRead_scalar]
    exact DFunLike.congr_fun (nativeLineCommonAtOneRead_left K) (MvPolynomial.C a)
  · rintro ⟨⟩
    change nativeLineCommonAtOneRead K (lineOtherRead K (lineX K)) = lineRead (RingHom.id K) (1 : K) (lineX K)
    rw [lineOtherRead_x, nativeLineCommonAtOneRead_inv, lineRead_x]

def nativeLineCommonAtOne : Spec (CommRingCat.of K) ⟶ lineCommon K :=
  exactSpecMap (nativeLineCommonAtOneRead K)

theorem nativeLineCommonAtOne_left :
    nativeLineCommonAtOne K ≫ lineLeft K = lineTestChart (RingHom.id K) (1 : K) := by
  change exactSpecMap (nativeLineCommonAtOneRead K) ≫ exactSpecMap (lineCommonRead K) =
    exactSpecMap (lineRead (RingHom.id K) (1 : K))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, nativeLineCommonAtOneRead_left]

theorem nativeLineCommonAtOne_right :
    nativeLineCommonAtOne K ≫ lineRight K = lineTestChart (RingHom.id K) (1 : K) := by
  change exactSpecMap (nativeLineCommonAtOneRead K) ≫ exactSpecMap (lineOtherRead K) =
    exactSpecMap (lineRead (RingHom.id K) (1 : K))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, nativeLineCommonAtOneRead_right]

def closedLaurentAtOne : ClosedVReferenceTorus K →+* K :=
  (nativeLineCommonAtOneRead K).comp (closedOrdinaryLaurentToLine K)

theorem closedLaurentAtOne_pos (P : Polynomial K) :
    closedLaurentAtOne K (closedVReferenceRead K P) = closedVPointValue K 1 P := by
  have h := DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) P
  change closedOrdinaryLaurentToLine K (closedVReferenceRead K P) =
      lineCommonRead K (closedOrdinaryPolynomialToLine K P) at h
  change nativeLineCommonAtOneRead K (closedOrdinaryLaurentToLine K (closedVReferenceRead K P)) = _
  rw [h]
  exact (DFunLike.congr_fun (nativeLineCommonAtOneRead_left K) (closedOrdinaryPolynomialToLine K P)).trans
    (DFunLike.congr_fun (closedOrdinaryLineTest_eval K 1) P)

theorem closedLaurentAtOne_neg (P : Polynomial K) :
    closedLaurentAtOne K (closedVReferenceNegative K P) = closedVPointValue K 1 P := by
  have h := DFunLike.congr_fun (closedOrdinaryLaurentToLine_neg K) P
  change closedOrdinaryLaurentToLine K (closedVReferenceNegative K P) =
      lineOtherRead K (closedOrdinaryPolynomialToLine K P) at h
  change nativeLineCommonAtOneRead K (closedOrdinaryLaurentToLine K (closedVReferenceNegative K P)) = _
  rw [h]
  exact (DFunLike.congr_fun (nativeLineCommonAtOneRead_right K) (closedOrdinaryPolynomialToLine K P)).trans
    (DFunLike.congr_fun (closedOrdinaryLineTest_eval K 1) P)

#print axioms nativeLineCommonAtOne_left
#print axioms nativeLineCommonAtOne_right
#print axioms closedLaurentAtOne_pos
#print axioms closedLaurentAtOne_neg
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
