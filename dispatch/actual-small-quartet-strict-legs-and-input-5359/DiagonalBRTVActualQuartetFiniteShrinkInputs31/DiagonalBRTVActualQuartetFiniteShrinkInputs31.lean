import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRawSmallGrades31
import HigherReconstruction.DiagonalBRTVActualQuartetShrinkCohomSeeds31
import HigherReconstruction.DiagonalBRTVActualQuartetShrinkLiftedSquares31

/-! Apply the actual small-support construction to the real
three intermediate parts of the checked quartet. All classes
seed the image by their literal representatives; the two lifted
interior squares transport the genuine homogeneous maps. -/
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


abbrev actualQuartetFiniteShrinkInputs31 :=
  ActualQuartetShrinkInputs31.ofCohomSeeds31
    (actualQuartetFiniteRawTables31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRawSmallGrade31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRawWordEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRawProjectiveEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

local notation "D₀" => actualQuartetFiniteShrinkInputs31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

abbrev actualQuartetFiniteSmallTable31 (v : QuartetShrinkVertex31) := (D₀).shrunkTable31 v

abbrev actualQuartetFiniteSmallLiftedIncl31 (v : QuartetShrinkVertex31) := (D₀).shrunkLiftedInclStrict31 v

theorem actualQuartetFiniteSmallLiftedIncl_quasi31 (v : QuartetShrinkVertex31)
    (A B : ActualQuartetFiniteIndex31 F v) :
    DiagonalTower.Quasi ((actualQuartetFiniteSmallLiftedIncl31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn v).map A B) :=
  ActualQuartetShrinkInputs31.ofCohomSeeds_incl_quasi31 _ _ _ _ v A B

#print axioms actualQuartetFiniteSmallTable31
#print axioms actualQuartetFiniteSmallLiftedIncl31
#print axioms actualQuartetFiniteSmallLiftedIncl_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
