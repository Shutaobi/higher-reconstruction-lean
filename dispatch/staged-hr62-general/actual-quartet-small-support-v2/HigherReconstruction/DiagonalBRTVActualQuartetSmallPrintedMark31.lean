import HigherReconstruction.DiagonalBRTVActualQuartetSmallCokerEta31
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPVTable31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31

/-! The original small route carries the original printed Fold
to the actual residue stalk. Its isomorphism is the same η
component followed by the literal original folded PV map. -/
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

def actualQuartetSmallPrintedEtaIso31 (hF : F ≠ 0) :=
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨nativeAllKoszulPrintedPointLabel31 hb⟩
  (actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X ≪≫
    actualSYReferenceFoldedPVTableIso31 k s h hb hF

def actualQuartetSmallPrinted_homRead31 (hF : F ≠ 0) :=
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨nativeAllKoszulPrintedPointLabel31 hb⟩
  let i := (actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).app X
  congrArg (fun f => i.hom ≫ f) (actualSYReferenceFoldedPVTableIso_hom31 k s h hb hF)

include h in
theorem actualQuartetSmallPrinted_carries31 (hF : F ≠ 0) :
    (actualSYCokerSmallRouteViaFiniteQuartet31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).carries
      (nativeAllKoszulPrintedPointLabel31 hb)
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule (Coh.residue R)) :=
  (Route.carries_iff_originalHZeroObjIso31 _ _ _).mpr
    ⟨actualQuartetSmallPrintedEtaIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn h hb hF⟩

#print axioms actualQuartetSmallPrintedEtaIso31
#print axioms actualQuartetSmallPrinted_homRead31
#print axioms actualQuartetSmallPrinted_carries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
