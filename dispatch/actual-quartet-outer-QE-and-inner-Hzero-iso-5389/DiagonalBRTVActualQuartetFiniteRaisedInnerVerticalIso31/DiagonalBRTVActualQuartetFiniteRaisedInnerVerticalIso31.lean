import HigherReconstruction.DiagonalBRTVActualQuartetFiniteVerticalQE31
import HigherReconstruction.DiagonalBRTVActualQuartetHZeroCompChangingLabels31

/-! Interior ordinary squares are the images of the exact
original homogeneous strict squares, read on the same source
and target labels. No ordinary dense matching substitutes for
the actual arrow comparison. -/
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


local notation "D₀" => actualQuartetFiniteShrinkInputs31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

def actualQuartetFiniteRaisedWordVerticalIso31 :
    (actualQuartetFiniteRaisedWordQE31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ⋙
      (actualQuartetFiniteCommonVerticalQE31
        s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ≅
    (actualQuartetFiniteWordVerticalQE31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ⋙
      (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31.functor := by
  let Vw := actualQuartetFiniteWordVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let Vb := actualQuartetFiniteCommonVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let L := strictOfOriginalArrow31 (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).toEmbedding.arrow
  let W := fixedObjRaisedInnerStrict31
    (actualQuartetFiniteRaisedWordEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
  let K := strictCompose31 L Vw
  let i := strictHZeroCompLabelled31 W Vb K (fun _ _ n x => (D₀).shrunkLiftedWordSquare31 n x.down)
  exact i ≪≫ (strictHZeroCompLabelled31 Vw L K (fun _ _ _ _ => rfl)).symm

def actualQuartetFiniteRaisedProjectiveVerticalIso31 :
    (actualQuartetFiniteRaisedProjectiveQE31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ⋙
      (actualQuartetFiniteCommonVerticalQE31
        s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ≅
    (actualQuartetFiniteProjectiveVerticalQE31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ⋙
      (nativeAllKoszulSecondRightQuasiEquiv31
        s Q Q₁ Q₂ a h₁ h₂ hK).originalHZeroEquiv31.functor := by
  let Vw := actualQuartetFiniteProjectiveVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let Vb := actualQuartetFiniteCommonVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let L := strictOfOriginalArrow31 (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK).toEmbedding.arrow
  let W := fixedObjRaisedInnerStrict31
    (actualQuartetFiniteRaisedProjectiveEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
  let K := strictCompose31 L Vw
  let i := strictHZeroCompLabelled31 W Vb K (fun _ _ n x => (D₀).shrunkLiftedProjectiveSquare31 n x.down)
  exact i ≪≫ (strictHZeroCompLabelled31 Vw L K (fun _ _ _ _ => rfl)).symm

#print axioms actualQuartetFiniteRaisedWordVerticalIso31
#print axioms actualQuartetFiniteRaisedProjectiveVerticalIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
