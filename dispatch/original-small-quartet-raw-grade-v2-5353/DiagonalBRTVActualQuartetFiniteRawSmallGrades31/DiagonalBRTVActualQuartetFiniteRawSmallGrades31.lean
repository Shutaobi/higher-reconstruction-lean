import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRawTables31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteCommonSmallGrades31

/-! Every actual retained graded cohomology is coefficient-small.
The mixed common cases use the literal common matching for the
same finite input code, not cardinality of the full raw dg Hom. -/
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


local notation "T₀" => actualQuartetFiniteRawTables31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "w₀" => actualQuartetFiniteWordObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "p₀" => actualQuartetFiniteProjObj31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

theorem actualQuartetFiniteRawSmallGrade31 (v : QuartetShrinkVertex31)
    (A B : ActualQuartetFiniteIndex31 F v) (n : ℤ) :
    Small.{u} (DiagonalClasses.H ((T₀ v).hom A B) n) := by
  cases v with
  | word => exact actualQuartetWordSmallGrade31 s hCW (w₀ A) (w₀ B) n
  | projective =>
    exact actualQuartetProjectiveSmallGrade31 s hCW Q₁ Q₂ a h₁ h₂ d hcard hObj hOn (p₀ A) (p₀ B) n
  | common =>
    change ActualQuartetFiniteCode31 F ⊕ ActualQuartetFiniteCode31 F at A B
    cases A with
    | inl A =>
      cases B with
      | inl B => exact actualQuartetCommonWordSmallGrade31 s Q a hK hCW (w₀ A) (w₀ B) n
      | inr B =>
        exact actualQuartetFiniteCommonWordProjectiveSmall31 (R:=R)
          s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A B n
    | inr A =>
      cases B with
      | inl B =>
        exact actualQuartetFiniteCommonProjectiveWordSmall31 (R:=R)
          s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A B n
      | inr B =>
        exact actualQuartetCommonProjectiveSmallGrade31 (R:=R)
          s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn (p₀ A) (p₀ B) n

#print axioms actualQuartetFiniteRawSmallGrade31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
