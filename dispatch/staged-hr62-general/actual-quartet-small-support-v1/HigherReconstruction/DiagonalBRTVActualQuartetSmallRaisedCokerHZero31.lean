import HigherReconstruction.DiagonalBRTVActualSYLiteralSmallRouteViaFiniteQuartet31
import HigherReconstruction.DiagonalBRTVQuartetCokerVerticalIso31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZeroSquare31

/-! The actual small Coker-direction route and the specific
raised small-support quartet have the same H⁰ after the endpoint
Hom raises. Each component is the exact 5030 direct-lowering
square for that actual edge; this is not arbitrary route lowering. -/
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


def actualSYRaisedFiniteCokerRoute31 :
    Route (liftHomCategory31 (ordinary F).model)
      (liftHomCategory31 (actualSYReferenceSingularity31 k (R:=R)).model) :=
  (Route.viaCommonQuartet31
    (actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)).symm

def actualQuartetSmallVsRaisedCokerHZero31 :
    (actualSYCokerSmallRouteViaFiniteQuartet31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor ⋙
        liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg ≅
    liftOriginalHZeroFunctor31 (ordinary F).model.dg ⋙
      (actualSYRaisedFiniteCokerRoute31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31.functor := by
  let L := actualQuartetFiniteRaisedCWQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let P := actualQuartetFiniteRaisedWordQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let G := actualQuartetFiniteRaisedProjectiveQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let H := actualQuartetFiniteRaisedFoldQE31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let D₀ := actualQuartetFiniteShrinkInputs31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let upW := liftOriginalHZeroFunctor31 (fixedQuartetObjUniverse31 (D₀.shrunkTable31 .word)).dg
  let upB := liftOriginalHZeroFunctor31 (fixedQuartetObjUniverse31 (D₀.shrunkTable31 .common)).dg
  let upP := liftOriginalHZeroFunctor31 (fixedQuartetObjUniverse31 (D₀.shrunkTable31 .projective)).dg
  let upSY := liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let upMF := liftOriginalHZeroFunctor31 (ordinary F).model.dg
  exact quartetCokerVerticalIso31
    (downLiftedQuasiEquivalence31 L).originalHZeroEquiv31
    (downLiftedQuasiEquivalence31 P).originalHZeroEquiv31
    (downLiftedQuasiEquivalence31 G).originalHZeroEquiv31
    (downLiftedQuasiEquivalence31 H).originalHZeroEquiv31
    L.originalHZeroEquiv31 P.originalHZeroEquiv31 G.originalHZeroEquiv31 H.originalHZeroEquiv31
    upW upB upP upSY upMF
    (downLiftedQuasiEquivalence_originalHZeroSquare31 L)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 P)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 G)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 H)

#print axioms actualSYRaisedFiniteCokerRoute31
#print axioms actualQuartetSmallVsRaisedCokerHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
