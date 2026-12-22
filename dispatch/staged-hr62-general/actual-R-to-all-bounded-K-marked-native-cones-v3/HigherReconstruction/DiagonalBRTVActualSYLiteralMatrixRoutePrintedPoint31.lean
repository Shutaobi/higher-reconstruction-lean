import HigherReconstruction.DiagonalBRTVActualSYLiteralMatrixRouteViaCommon31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31

/-! The larger-Hom-universe route really carries the original κ
stalk to the printed literal fold, through its actual two-term
projective K label. No mark is postulated as an extra input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory BoundedCoh BoundedQuotient KoszulBounded31 SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s Q)
variable (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 4700

include h in
theorem actualSYLiteralMatrixRouteViaCommon_carriesPrintedPoint31 (hF : F ≠ 0) :
    (actualSYLiteralMatrixRouteViaCommon31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).carries
      (object (Coh.residue R)) (show Z2.Label F from ULift.up (Z2.fold (point hb))) :=
  actualSYLiteralMatrixRouteViaCommon_carries31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
    (object (Coh.residue R)) (nativeAllKoszulLiteralPointProjective31 hb)
    (show Z2.Label F from ULift.up (Z2.fold (point hb)))
    ⟨nativeAllKoszulLiteralPointMatch31 s Q h hb a hF⟩
    ⟨nativeAllKoszulLiteralPointFoldLiftMatch31 hb⟩

#print axioms actualSYLiteralMatrixRouteViaCommon_carriesPrintedPoint31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
