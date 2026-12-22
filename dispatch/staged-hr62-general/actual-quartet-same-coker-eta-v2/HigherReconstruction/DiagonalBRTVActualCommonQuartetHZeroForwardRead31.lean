import HigherReconstruction.DiagonalBRTVActualSYLiteralMatrixRouteViaCommon31
import HigherReconstruction.DiagonalBRTVActualCommonQuartetNativeHZero31
import HigherReconstruction.DiagonalBRTVActualCWQuartetLeftTheta31
import HigherReconstruction.DiagonalBRTVActualQuartetFoldDownRead31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalUpSame31
import HigherReconstruction.DiagonalBRTVOriginalQuartetForwardCoker31

/-! The H⁰ of the checked actual 5214 quartet, with the explicit
endpoint Hom resizing, agrees with the same canonical Θ followed
by the original native R/K and Fold ordinary comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open SYStalk.OmegaCup31
open TableHomLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4700

abbrev actualCommonQuartetSmallHZeroEquiv31 :=
  let U := liftTableHZeroEquivalence31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let V := liftTableHZeroEquivalence31 (Z2.literal (algebraMap k (P k I)) F).dg
  let r := actualSYLiteralMatrixRouteViaCommon31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  (U.trans r.originalHZeroEquiv31).trans V.symm

def actualCommonQuartetNativeTailRead31 :=
  let PL := (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31
  let G := (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK).originalHZeroEquiv31
  let H := (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31
      s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn).originalHZeroEquiv31
  let U := actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂
  let W := nativeWordAllKoszulSourceFromSecond31 (k:=k) (R:=R)
  let N := nativeKoszulAfterPerf31 s
  let p : PL.functor = nativeWordAllKoszulLeftHZero31 s Q := rfl
  let q : nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂ = G.functor := rfl
  let mid : W ⋙ PL.functor ≅ N ⋙ (U.inverse ⋙ G.functor) :=
    Functor.isoWhiskerLeft W (eqToIso p) ≪≫ actualCommonQuartetNativeHZeroIso31 s Q Q₁ Q₂ a h₁ h₂ hK ≪≫
      Functor.isoWhiskerLeft N (Functor.isoWhiskerLeft U.inverse (eqToIso q))
  originalQuartetCommonTail31 PL G H U W N (nativeKoszulActualFoldAfterPerf31 s a)
    (liftTableHZeroDown31 (Z2.literal (algebraMap k (P k I)) F).dg)
    mid (actualQuartetFoldDownRead31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)

def actualCommonQuartetHZeroForwardRead31 :
    (actualCommonQuartetSmallHZeroEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).functor ≅
    (actualSYReferenceSecondEquiv31 k s hCW).inverse ⋙
      (nativeKoszulAfterPerf31 s ⋙ nativeKoszulActualFoldAfterPerf31 s a) := by
  let L := (nativeWordCWQuasiEquiv31 k s hCW).originalHZeroEquiv31
  let PL := (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31
  let G := (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK).originalHZeroEquiv31
  let H := (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31
      s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn).originalHZeroEquiv31
  let Up := liftTableHZeroEquivalence31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let V := liftTableHZeroEquivalence31 (Z2.literal (algebraMap k (P k I)) F).dg
  let W := nativeWordAllKoszulSourceFromSecond31 (k:=k) (R:=R)
  let Θ := actualSYReferenceSecondEquiv31 k s hCW
  let f : W ⋙ L.functor ≅ Θ.functor ⋙ Up.functor :=
    actualCWQuartetLeftTheta31 k s hCW ≪≫ Functor.isoWhiskerLeft Θ.functor
      (eqToIso (liftTableHZeroUp_eq_liftOriginal31 (actualSYReferenceSingularity31 k (R:=R)).model.dg).symm)
  exact originalQuartetForwardComparison31 L PL G H Up V Θ W
    (nativeKoszulAfterPerf31 s) (nativeKoszulActualFoldAfterPerf31 s a)
    f (actualCommonQuartetNativeTailRead31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualCommonQuartetSmallHZeroEquiv31
#print axioms actualCommonQuartetNativeTailRead31
#print axioms actualCommonQuartetHZeroForwardRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
