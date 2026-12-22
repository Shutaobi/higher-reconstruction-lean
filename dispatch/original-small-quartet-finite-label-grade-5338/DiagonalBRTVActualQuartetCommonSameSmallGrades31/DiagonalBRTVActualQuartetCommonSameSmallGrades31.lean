import HigherReconstruction.DiagonalBRTVActualQuartetEndLegSmallGrades31

/-! All grades between two original common-model images from the
same leg have small cohomology, by its own checked chain quasi. -/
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

include a hK hCW in
theorem actualQuartetCommonWordSmallGrade31 (A B : BoundedCoh R) (n : ℤ) :
    Small.{u} (DiagonalClasses.H (Q.dg.hom (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)) n) := by
  letI := actualQuartetWordSmallGrade31 s hCW A B n
  let e := nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK
  exact smallGrade_to_actualQuasi31 (e.toEmbedding.arrow.f A B) (e.toEmbedding.arrow.quasi A B) n

include a h₁ h₂ hK hCW d hcard hObj hOn in
theorem actualQuartetCommonProjectiveSmallGrade31 (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    Small.{u} (DiagonalClasses.H (Q.dg.hom A.val B.val) n) := by
  letI := actualQuartetProjectiveSmallGrade31 s hCW Q₁ Q₂ a h₁ h₂ d hcard hObj hOn A B n
  let e := nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK
  exact smallGrade_to_actualQuasi31 (e.toEmbedding.arrow.f A B) (e.toEmbedding.arrow.quasi A B) n

#print axioms actualQuartetCommonWordSmallGrade31
#print axioms actualQuartetCommonProjectiveSmallGrade31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
