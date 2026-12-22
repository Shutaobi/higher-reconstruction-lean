import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulLeftQuasiEquiv31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondRightQuasiEquiv31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldQuasiEquivDirect31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVRouteViaCommonQuartet31

/-! The actual dg zigzag between the canonical full SY and the
actual original literal matrix model. The endpoints are Hom-lifted,
not an unlifted arbitrary Raw interface. Each leg is the literal
strict map already identified, with named comparison cuts exposed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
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
set_option maxRecDepth 4700

abbrev nativeActualLiteralMatrixLiftModel31 (F : P k I) :
    PointRecovery.Morita.Category.{u,u+1,u+1} k :=
  ⟨Z2.Label F,liftTable (Z2.literal (algebraMap k (P k I)) F).dg⟩

def actualSYLiteralMatrixRouteViaCommon31 :
    Route (nativeWordCWTargetModel31 k R) (nativeActualLiteralMatrixLiftModel31 F) :=
  Route.viaCommonQuartet31
    (nativeWordCWQuasiEquiv31 k s hCW)
    (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK)
    (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK)
    (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)

theorem actualSYLiteralMatrixRouteViaCommon_carries31
    (A : BoundedCoh R) (B : actualKoszulFiniteProjectiveObj31 F) (Z : Z2.Label F)
    (hκ : Nonempty (Q.dg.Match (nativeKoszulObj31 s A) B.val))
    (hZ : Nonempty ((nativeActualLiteralMatrixLiftModel31 F).dg.Match (actualCohsFoldLabel31 B) Z)) :
    (actualSYLiteralMatrixRouteViaCommon31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).carries A Z :=
  Route.viaCommonQuartet_carries31
    (nativeWordCWQuasiEquiv31 k s hCW)
    (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK)
    (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK)
    (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)
    A B ⟨Table.Match.refl _ _⟩ hκ hZ

#print axioms actualSYLiteralMatrixRouteViaCommon31
#print axioms actualSYLiteralMatrixRouteViaCommon_carries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
