import HigherReconstruction.DiagonalBRTVActualNativeFoldSigmaDepthOntoComplete31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldQuasiEquiv31

/-! The actual strict second Drinfeld Fold is a quasi-equivalence to
the same sized literal model. The named free dg quotient model and
both ingresses are unchanged. The surviving published clauses are
identified, not silently promoted from a kernel-check receipt. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
set_option maxRecDepth 4300

def actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_depth_onto31
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F))
    (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
    (hCW : CW93PublishedFiniteStatement31 k R) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s) :
    HigherReconstruction.PointRecovery.Morita.QuasiEquivalence ⟨actualKoszulFiniteProjectiveObj31 F,Q₂.dg⟩
      ⟨_,liftTable (Z2.literal (algebraMap k (P k I)) F).dg⟩ :=
  actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_native31 s Q₁ Q₂ a h₁ h₂
    (actualNativeFoldAfterPerf_isEquivalence_of_depth_onto31 k s a hCW d hcard hObj hOn)

#print axioms actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_depth_onto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
