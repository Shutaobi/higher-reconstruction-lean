import HigherReconstruction.DiagonalBRTVActualQuartetSmallRaisedCokerHZero31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedOuterVerticalIso31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedInnerVerticalIso31

/-! Compare the actual H⁰ of the Hom-raised small construction
to the same checked large quartet. The comparison pastes the
four actual vertical ordinary strict squares. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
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


def actualQuartetRaisedSmallVsLargeCokerHZero31 :
    (actualSYRaisedFiniteCokerRoute31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ≅
    ((actualSYLiteralMatrixRouteViaCommon31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).symm).originalHZeroEquiv31.functor := by
  let L₀ := (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31
  let P₀ := (actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31
  let G₀ := (actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31
  let H₀ := (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31
  let L := (nativeWordCWQuasiEquiv31 k s hCW).originalHZeroEquiv31
  let P := (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31
  let G := (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK).originalHZeroEquiv31
  let H := (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31
    s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn).originalHZeroEquiv31
  let Vw := (actualQuartetFiniteWordVerticalQE31
    s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor
  let Vb := (actualQuartetFiniteCommonVerticalQE31
    s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor
  let Vp := (actualQuartetFiniteProjectiveVerticalQE31
    s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor
  let e := quartetCokerVerticalIso31 L₀ P₀ G₀ H₀ L P G H Vw Vb Vp (𝟭 _) (𝟭 _)
    (Functor.rightUnitor L₀.functor ≪≫
      actualQuartetFiniteRaisedCWVerticalIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWordVerticalIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjectiveVerticalIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (Functor.rightUnitor H₀.functor ≪≫
      actualQuartetFiniteRaisedFoldVerticalIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
  exact (Functor.rightUnitor _).symm ≪≫ e ≪≫ Functor.leftUnitor _

#print axioms actualQuartetRaisedSmallVsLargeCokerHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
