import HigherReconstruction.DiagonalBRTVActualQuartetCommonSameSmallGrades31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteCommonSeedMatch31

/-! For a mixed pair of actual common labels, postcompose by the
same chosen H⁰ counit Match. Its native chain map is a genuine quasi
on every grade. Thus no size condition on ambient Q_all Hom is needed. -/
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

private abbrev wordLabel31 (A : LiteralFiniteIndexFactor31 (P k I) F) :=
  nativeKoszulObj31 s (actualQuartetFiniteWordSeedLabel31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A)
private abbrev projectiveLabel31 (A : LiteralFiniteIndexFactor31 (P k I) F) :=
  (actualQuartetFiniteProjectiveSeedLabel31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn A).val
local notation "W₀" => wordLabel31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "P₀" => projectiveLabel31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

theorem actualQuartetFiniteCommonWordProjectiveSmall31
    (A B : LiteralFiniteIndexFactor31 (P k I) F) (n : ℤ) :
    Small.{u} (DiagonalClasses.H (Q.dg.hom (W₀ A) (P₀ B)) n) := by
  let w := actualQuartetFiniteWordSeedLabel31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  letI := actualQuartetCommonWordSmallGrade31 s Q a hK hCW (w A) (w B) n
  let m := actualQuartetFiniteCommonSeedMatch31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn B
  exact smallGrade_to_actualQuasi31 (Q.dg.post (W₀ A) m.f) (m.post_quasi (W₀ A)) n

theorem actualQuartetFiniteCommonProjectiveWordSmall31
    (A B : LiteralFiniteIndexFactor31 (P k I) F) (n : ℤ) :
    Small.{u} (DiagonalClasses.H (Q.dg.hom (P₀ A) (W₀ B)) n) := by
  let p := actualQuartetFiniteProjectiveSeedLabel31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn
  letI := actualQuartetCommonProjectiveSmallGrade31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn (p A) (p B) n
  let m := (actualQuartetFiniteCommonSeedMatch31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn B).rev
  exact smallGrade_to_actualQuasi31 (Q.dg.post (P₀ A) m.f) (m.post_quasi (P₀ A)) n

#print axioms actualQuartetFiniteCommonWordProjectiveSmall31
#print axioms actualQuartetFiniteCommonProjectiveWordSmall31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
