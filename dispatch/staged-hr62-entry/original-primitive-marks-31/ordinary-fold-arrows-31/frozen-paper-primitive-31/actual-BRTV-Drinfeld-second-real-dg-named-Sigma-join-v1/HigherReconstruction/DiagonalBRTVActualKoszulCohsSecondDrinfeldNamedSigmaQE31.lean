import HigherReconstruction.DiagonalBRTVActualNativeFoldEquivNamedSigma31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldQuasiEquiv31

/-! Consume the precise named same-Sigma inverse on the actual
sized second dg Fold. This removes a free H₂-equivalence input
while retaining both exact named quotient localization premises
and the actual all-closed-arrow Coker readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31 Fibre
open TableHomLift31 (liftTable)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

def actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_namedSigma31
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization (actualKoszulCohsHZeroQuasi31 F))
    (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
    (hCW : CW93PublishedFiniteStatement31 k R) (hObj : SecondDerivedPresentedStalkCover31 k s)
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k s)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    HigherReconstruction.PointRecovery.Morita.QuasiEquivalence ⟨actualKoszulFiniteProjectiveObj31 F,Q₂.dg⟩
      ⟨_,liftTable (Z2.literal (algebraMap k (P k I)) F).dg⟩ :=
  actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_native31 s Q₁ Q₂ a h₁ h₂
    (actualNativeFoldAfterPerf_isEquivalence_of_namedSigma31 k s a hCW hObj hMap w)

#print axioms actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_namedSigma31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
