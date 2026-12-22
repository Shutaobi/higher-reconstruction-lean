import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldQuasiEquivDirect31
import HigherReconstruction.DiagonalBRTVStrictQEOriginalHZeroRead31

/-! The true 4960 Fold edge, after the actual Hom-down functor,
is the original native Fold comparison of 4809. Retain the
precise chosen Q₁/Q₂, their H⁰ localizations, and same Coker cut. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open SYStalk.OmegaCup31
open TableHomLift31 (liftTableHZeroDown31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4700

def actualQuartetFoldDownRead31 :
    (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31
      s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn).originalHZeroEquiv31.functor ⋙
      liftTableHZeroDown31 (Z2.literal (algebraMap k (P k I)) F).dg ≅
    (actualKoszulCohsSecondDrinfeldLiftNativeEquiv31 s Q₁ Q₂ a h₁ h₂).functor ⋙
      nativeKoszulActualFoldAfterPerf31 s a := by
  let V := actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a
  let hFold := actualNativeFold_isEquivalence_of_directCokerRead31 k s a hCW d hcard hObj hOn
  let e := V.originalHZeroEquiv_functor_eq31 (actualKoszulCohsSecondDrinfeldLiftShifts31 Q₁ Q₂)
    (actualKoszulCohsSecondDrinfeldFoldHZeroEquiv_of_native31 s Q₁ Q₂ a h₁ h₂ hFold)
  exact Functor.isoWhiskerRight (eqToIso e) (liftTableHZeroDown31 (Z2.literal (algebraMap k (P k I)) F).dg) ≪≫
    actualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31 s Q₁ Q₂ a h₁ h₂

#print axioms actualQuartetFoldDownRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
