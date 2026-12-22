import HigherReconstruction.DiagonalBRTVActualCommonQuartetHZeroForwardRead31
import HigherReconstruction.DiagonalBRTVActualSecondFoldCokerDirectInverse31
import HigherReconstruction.DiagonalBRTVOriginalQuartetLiftedEta31
import HigherReconstruction.DiagonalBRTVOrdCoker

/-! Ordinary normalization of the actual reversed 5214 route.
The functor is its actual H⁰, not an arbitrary equivalence. The
same canonical Coker comparison, verified from the original
two-term augmentation, supplies η. This does not unlift a dg route. -/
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

def actualCommonQuartetCokerOrdinaryEta31 :
    (actualCommonQuartetSmallHZeroEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).inverse ≅
      actualSYReferenceLiteralCokerFunctor31 k s a :=
  let Σ := actualSYReferenceLiteralCokerFunctor31 k s a
  let Θ := actualSYReferenceSecondEquiv31 k s hCW
  let Fold := nativeKoszulActualFoldAfterPerf31 s a
  originalCokerNormalizeInverse31 _ Σ
    (Functor.isoWhiskerLeft Σ
        (actualCommonQuartetHZeroForwardRead31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) ≪≫
      Functor.isoWhiskerLeft Σ (Functor.isoWhiskerLeft Θ.inverse
        (Functor.isoWhiskerRight (eqToIso (nativeKoszulAfterPerfEquiv_affine_functor31 s a).symm) Fold)) ≪≫
      actualSecondFoldCokerDirectInverseLaw31 k s a hCW)

def actualCommonQuartetCokerLiftedEta31 :
    liftOriginalHZeroFunctor31 (ordinary F).model.dg ⋙
      ((actualSYLiteralMatrixRouteViaCommon31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).symm).originalHZeroEquiv31.functor ≅
    actualSYReferenceLiteralCokerFunctor31 k s a ⋙
      liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg := by
  let L := (ordinary F).model.dg
  let T := (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let U := liftTableHZeroEquivalence31 T
  let V := liftTableHZeroEquivalence31 L
  let r := (actualSYLiteralMatrixRouteViaCommon31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).originalHZeroEquiv31
  let S := actualSYReferenceLiteralCokerFunctor31 k s a
  exact Functor.isoWhiskerRight (eqToIso (liftTableHZeroUp_eq_liftOriginal31 L).symm) r.inverse ≪≫
    originalQuartetLiftedEtaOfSmall31 U r V S
      (actualCommonQuartetCokerOrdinaryEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) ≪≫
    Functor.isoWhiskerLeft S (eqToIso (liftTableHZeroUp_eq_liftOriginal31 T))

#print axioms actualCommonQuartetCokerOrdinaryEta31
#print axioms actualCommonQuartetCokerLiftedEta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
