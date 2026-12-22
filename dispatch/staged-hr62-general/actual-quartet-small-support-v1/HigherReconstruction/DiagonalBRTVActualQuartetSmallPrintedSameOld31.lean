import HigherReconstruction.DiagonalBRTVActualQuartetSmallEtaRaiseRead31
import HigherReconstruction.DiagonalBRTVActualCommonQuartetPrintedEtaArrow31

/-! Check the descended printed class against the same specific
already verified 5327 big printed isomorphism. The two preceding
comparison components are the actual low→raised→old homotopy
comparisons at that same Fold label. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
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


variable {b : I → P k I}
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

abbrev actualQuartetPrintedLiteralHZeroLabel31 :
    Table.OriginalHZeroObj31 (ordinary F).model.dg :=
  ⟨nativeAllKoszulPrintedPointLabel31 hb⟩

abbrev actualQuartetPrintedRaisedCompare31 :=
  Functor.isoWhiskerLeft (liftOriginalHZeroFunctor31 (ordinary F).model.dg)
    (actualQuartetRaisedSmallVsLargeCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

theorem actualQuartetSmallPrintedHomUp_sameOld31 (hF : F ≠ 0) :
    (liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg).map
      (actualQuartetSmallPrintedEtaIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn h hb hF).hom =
    ((actualQuartetSmallVsRaisedCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app
        (actualQuartetPrintedLiteralHZeroLabel31 hb) ≪≫
      (actualQuartetPrintedRaisedCompare31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app
        (actualQuartetPrintedLiteralHZeroLabel31 hb) ≪≫
      actualCommonQuartetPrintedEtaIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn h hb hF).hom := by
  let X := actualQuartetPrintedLiteralHZeroLabel31 hb
  let U := liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let i := (actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  let e₁ := (actualQuartetSmallVsRaisedCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  let e₂ := (actualQuartetPrintedRaisedCompare31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  let e₃ := (actualCommonQuartetCokerLiftedEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  let j := actualSYReferenceFoldedPVTableIso31 k s h hb hF
  have hi : U.map i.hom = (e₁ ≪≫ e₂ ≪≫ e₃).hom :=
    actualQuartetSmallCokerEtaHomUp_read31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn X
  change U.map (i.hom ≫ j.hom) = (e₁ ≪≫ e₂ ≪≫ (e₃ ≪≫ U.mapIso j)).hom
  rw [U.map_comp,hi]
  simp only [Iso.trans_hom,Functor.mapIso_hom,CategoryTheory.Category.assoc]

#print axioms actualQuartetSmallPrintedHomUp_sameOld31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
