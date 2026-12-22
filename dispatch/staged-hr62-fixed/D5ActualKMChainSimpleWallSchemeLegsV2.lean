import D5ActualKMChainSimpleWallLaurentWholeRight
import D5ActualOrdinaryPolynomialToNativeRelativeLine
import HROriginalKMSecondSixPairPullbacks

/-! The actual relative P¹ affine legs and common Laurent leg
in the original native six-chart KM atlas. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalAdjacentVPair
open HROriginalSecondToFirst HROriginalSecondSixthGlue HROriginalSecondSixPairPullbacks
open OriginalRatioAmbient.HROriginalSecondVAtlasPairs UniversalResidual.HROriginalSecondPivotSpec
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

def actualKMChainWallLineLeftMap :
    lineAffine (ActualKMChainSimpleWallBase K j) ⟶ chart K (some j.castSucc) :=
  exactSpecMap ((nativeOrdinaryLinePolynomialRead _).comp (actualKMChainSimpleWallPivotRead K j false))

def actualKMChainWallLineRightMap :
    lineAffine (ActualKMChainSimpleWallBase K j) ⟶ chart K (some j.succ) :=
  exactSpecMap ((nativeOrdinaryLinePolynomialRead _).comp (actualKMChainSimpleWallPivotRead K j true))

def actualKMChainWallLineCommonMap :
    lineCommon (ActualKMChainSimpleWallBase K j) ⟶ literalSixPairChart K (some j.castSucc) (some j.succ) :=
  exactSpecMap ((nativeOrdinaryLineLaurentRead _).comp (actualKMChainSimpleWallPairRead K j))

theorem actualKMChainWallLineCommonMap_fst :
    actualKMChainWallLineCommonMap K j ≫ literalSixPairFst K (some j.castSucc) (some j.succ) =
      lineLeft (ActualKMChainSimpleWallBase K j) ≫ actualKMChainWallLineLeftMap K j := by
  let R := ActualKMChainSimpleWallBase K j
  change exactSpecMap ((nativeOrdinaryLineLaurentRead R).comp (actualKMChainSimpleWallPairRead K j)) ≫
      exactSpecMap (originalAdjacentVPairLeft K j) =
    exactSpecMap (lineCommonRead R) ≫
      exactSpecMap ((nativeOrdinaryLinePolynomialRead R).comp (actualKMChainSimpleWallPivotRead K j false))
  rw [exactSpecMap, exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change nativeOrdinaryLineLaurentRead R (actualKMChainSimpleWallPairRead K j (originalAdjacentVPairLeft K j a)) =
    lineCommonRead R (nativeOrdinaryLinePolynomialRead R (actualKMChainSimpleWallPivotRead K j false a))
  rw [actualKMChainSimpleWallPairRead_left]
  exact DFunLike.congr_fun (nativeOrdinaryLineLaurentRead_pos R) _

theorem actualKMChainWallLineCommonMap_snd :
    actualKMChainWallLineCommonMap K j ≫ literalSixPairSnd K (some j.castSucc) (some j.succ) =
      lineRight (ActualKMChainSimpleWallBase K j) ≫ actualKMChainWallLineRightMap K j := by
  let R := ActualKMChainSimpleWallBase K j
  have hs : literalSixPairSnd K (some j.castSucc) (some j.succ) =
      exactSpecMap (originalAdjacentVPairRight K j) := by
    simp only [literalSixPairSnd, vAtlasT, vAtlasF, OriginalRatioAmbient.HROriginalSecondPivotUnion.pivotOpen, exactSpecMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, originalAdjacentVPairRight]
  rw [hs]
  change exactSpecMap ((nativeOrdinaryLineLaurentRead R).comp (actualKMChainSimpleWallPairRead K j)) ≫
      exactSpecMap (originalAdjacentVPairRight K j) =
    exactSpecMap (lineOtherRead R) ≫
      exactSpecMap ((nativeOrdinaryLinePolynomialRead R).comp (actualKMChainSimpleWallPivotRead K j true))
  rw [exactSpecMap, exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change nativeOrdinaryLineLaurentRead R (actualKMChainSimpleWallPairRead K j (originalAdjacentVPairRight K j a)) =
    lineOtherRead R (nativeOrdinaryLinePolynomialRead R (actualKMChainSimpleWallPivotRead K j true a))
  rw [actualKMChainSimpleWallPairRead_right]
  exact DFunLike.congr_fun (nativeOrdinaryLineLaurentRead_neg R) _

#print axioms actualKMChainWallLineCommonMap_fst
#print axioms actualKMChainWallLineCommonMap_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
