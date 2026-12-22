import HigherReconstruction.DiagonalBRTVActualQuartetFiniteSeedLabels31
import HigherReconstruction.DiagonalBRTVHZeroIsoExactMatch31

/-! The two genuine common labels of the same finite seed are
matched by the exact common-model counit already used to choose
the Word seed. No alternate common comparison is picked. -/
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

def actualQuartetFiniteCommonSeedMatch31 (A : LiteralFiniteIndexFactor31 (P k I) F) :
    Q.dg.Match
      (nativeKoszulObj31 s (actualQuartetFiniteWordSeedLabel31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A))
      (actualQuartetFiniteProjectiveSeedLabel31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn A).val :=
  Table.originalHZeroIsoExactMatch31 Q.dg
    (actualQuartetFiniteWordSeedCommonIso31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A)

#print axioms actualQuartetFiniteCommonSeedMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
