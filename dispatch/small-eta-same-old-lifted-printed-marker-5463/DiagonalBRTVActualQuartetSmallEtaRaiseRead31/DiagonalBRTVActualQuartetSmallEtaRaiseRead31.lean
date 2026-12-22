import HigherReconstruction.DiagonalBRTVActualQuartetSmallPrintedMark31

/-! Exact component readback for the *same* descended η. Its
ordinary component Hom-raises to the concrete pasted large η
component, with the literal folded PV map on the printed object. -/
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


abbrev actualQuartetSmallCokerRaisedEtaRead31 :=
  actualQuartetSmallVsRaisedCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn ≪≫
  Functor.isoWhiskerLeft (liftOriginalHZeroFunctor31 (ordinary F).model.dg)
    (actualQuartetRaisedSmallVsLargeCokerHZero31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) ≪≫
  actualCommonQuartetCokerLiftedEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

theorem actualQuartetSmallCokerEtaHomUp_read31 (X : Table.OriginalHZeroObj31 (ordinary F).model.dg) :
    (liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg).map
      ((actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X).hom =
    ((actualQuartetSmallCokerRaisedEtaRead31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X).hom :=
  map_downLiftedOriginalHZeroObjIso_hom31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
    ((actualQuartetSmallCokerRaisedEtaRead31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X)

variable {b : I → P k I}
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

def actualQuartetSmallPrintedEtaHomUp_read31 (hF : F ≠ 0) :=
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨nativeAllKoszulPrintedPointLabel31 hb⟩
  let U := liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let i := (actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  let j := actualSYReferenceFoldedPVTableIso31 k s h hb hF
  (U.map_comp i.hom j.hom).trans
    (congrArg₂ (· ≫ ·)
      (actualQuartetSmallCokerEtaHomUp_read31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn X)
      (congrArg (fun f => U.map f) (actualSYReferenceFoldedPVTableIso_hom31 k s h hb hF)))

#print axioms actualQuartetSmallCokerEtaHomUp_read31
#print axioms actualQuartetSmallPrintedEtaHomUp_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
