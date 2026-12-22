import HigherReconstruction.DiagonalBRTVActualQuartetSmallCohomGrade31
import HigherReconstruction.DiagonalBRTVActualSYLiteralMatrixRouteViaCommon31

/-! The actual Word and projective Q₂ graded cohomologies are
coefficient-universe-small by their *original* checked CW and
Fold dg legs. This does not assert the same for their full raw Homs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4700

include s hCW in
theorem actualQuartetWordSmallGrade31 (A B : BoundedCoh R) (n : ℤ) :
    Small.{u} (DiagonalClasses.H ((nativeWordTable31 k (nativePerfectK31 R)).hom A B) n) := by
  let e := nativeWordCWQuasiEquiv31 k s hCW
  exact smallGrade_of_actualHomLiftQuasi31 _ ((actualSYTable31 k (R:=R)).hom A B)
    (e.toEmbedding.arrow.f A B) (e.toEmbedding.arrow.quasi A B) n

variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)

include a h₁ h₂ hCW d hcard hObj hOn in
theorem actualQuartetProjectiveSmallGrade31 (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    Small.{u} (DiagonalClasses.H (Q₂.dg.hom A B) n) := by
  let e := actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31
    s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn
  let T := (Z2.literal (algebraMap k (P k I)) F).dg
  exact smallGrade_of_actualHomLiftQuasi31 _ (T.hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B))
    (e.toEmbedding.arrow.f A B) (e.toEmbedding.arrow.quasi A B) n

#print axioms actualQuartetWordSmallGrade31
#print axioms actualQuartetProjectiveSmallGrade31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
