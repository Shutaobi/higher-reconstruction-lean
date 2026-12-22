import HigherReconstruction.DiagonalBRTVActualSYLiteralMatrixRouteViaCommon31
import HigherReconstruction.DiagonalBRTVLiteralFiniteIndexSkeleton31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Select actual labels for small-support evaluation from the
coefficient-universe literal finite-matrix codes, through the
original exact Fold, right-to-common, and left-to-common legs.
These are the counits of the actual dg route on H⁰, not an
assumed abstract equivalence and not yet a small dg route. -/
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
variable (hCW : CW93PublishedFiniteStatement31 k R) (n : ℕ) (hcard : Fintype.card I = n+1)
variable (hObj : SecondDerivedMCMStalkCover31 R n) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4700

abbrev actualQuartetFiniteSeedHZeroLabel31 (A : LiteralFiniteIndexFactor31 (P k I) F) :
    Table.OriginalHZeroObj31 (liftTable (Z2.literal (algebraMap k (P k I)) F).dg) :=
  ⟨literalFiniteIndexSkeletonLabel31 A⟩

abbrev actualQuartetFiniteProjectiveSeedEquiv31 :=
  (actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31
    s Q₁ Q₂ a h₁ h₂ hCW n hcard hObj hOn).originalHZeroEquiv31

def actualQuartetFiniteProjectiveSeedLabel31 (A : LiteralFiniteIndexFactor31 (P k I) F) :
    actualKoszulFiniteProjectiveObj31 F :=
  ((actualQuartetFiniteProjectiveSeedEquiv31 s Q₁ Q₂ a h₁ h₂ hCW n hcard hObj hOn).inverse.obj
    (actualQuartetFiniteSeedHZeroLabel31 A)).val

def actualQuartetFiniteProjectiveSeedFoldIso31 (A : LiteralFiniteIndexFactor31 (P k I) F) :=
  (actualQuartetFiniteProjectiveSeedEquiv31 s Q₁ Q₂ a h₁ h₂ hCW n hcard hObj hOn).counitIso.app
    (actualQuartetFiniteSeedHZeroLabel31 A)

def actualQuartetFiniteCommonSeedObj31 (A : LiteralFiniteIndexFactor31 (P k I) F) :
    Table.OriginalHZeroObj31 Q.dg :=
  (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK).originalHZeroEquiv31.functor.obj
    ⟨actualQuartetFiniteProjectiveSeedLabel31 s Q₁ Q₂ a h₁ h₂ hCW n hcard hObj hOn A⟩

def actualQuartetFiniteWordSeedLabel31 (A : LiteralFiniteIndexFactor31 (P k I) F) : BoundedCoh R :=
  ((nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31.inverse.obj
    (actualQuartetFiniteCommonSeedObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW n hcard hObj hOn A)).val

def actualQuartetFiniteWordSeedCommonIso31 (A : LiteralFiniteIndexFactor31 (P k I) F) :=
  (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31.counitIso.app
    (actualQuartetFiniteCommonSeedObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW n hcard hObj hOn A)

#print axioms actualQuartetFiniteProjectiveSeedLabel31
#print axioms actualQuartetFiniteProjectiveSeedFoldIso31
#print axioms actualQuartetFiniteCommonSeedObj31
#print axioms actualQuartetFiniteWordSeedLabel31
#print axioms actualQuartetFiniteWordSeedCommonIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
