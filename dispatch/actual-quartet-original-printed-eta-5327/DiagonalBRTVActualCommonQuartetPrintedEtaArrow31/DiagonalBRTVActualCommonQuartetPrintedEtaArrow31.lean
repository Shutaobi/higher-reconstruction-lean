import HigherReconstruction.DiagonalBRTVActualCommonQuartetCokerEta31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPVTable31
import HigherReconstruction.DiagonalBRTVOriginalIsoMapHomRead31

/-! The same actual lifted η at the printed Fold label composes
with the original folded (2.19) coker map to κ. The class of the
arrow is the one read by the actual SY ordinary projection,
not obtained by changing a Match witness arbitrarily. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
open SYStalk.OmegaCup31 SYStalk.StalkBounded
open TableHomLift31 (liftOriginalHZeroFunctor31 originalIsoTransMap_homRead31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 4700

def actualCommonQuartetPrintedEtaIso31 (hF : F ≠ 0) :=
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨nativeAllKoszulPrintedPointLabel31 hb⟩
  let U := liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  (actualCommonQuartetCokerLiftedEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X ≪≫
    U.mapIso (actualSYReferenceFoldedPVTableIso31 k s h hb hF)

def actualCommonQuartetPrintedEta_homRead31 (hF : F ≠ 0) :=
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨nativeAllKoszulPrintedPointLabel31 hb⟩
  let U := liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let e := (actualCommonQuartetCokerLiftedEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  originalIsoTransMap_homRead31 U e
    (actualSYReferenceFoldedPVTableIso31 k s h hb hF)
    ((actualSYReferenceCoherentTableProjection31 k R).map (show
      (⟨s.entryCok (Z2.fold (point hb))⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
        from s.foldedPVEntryArrow31 h hb))
    (actualSYReferenceFoldedPVTableIso_hom31 k s h hb hF)

#print axioms actualCommonQuartetPrintedEtaIso31
#print axioms actualCommonQuartetPrintedEta_homRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
