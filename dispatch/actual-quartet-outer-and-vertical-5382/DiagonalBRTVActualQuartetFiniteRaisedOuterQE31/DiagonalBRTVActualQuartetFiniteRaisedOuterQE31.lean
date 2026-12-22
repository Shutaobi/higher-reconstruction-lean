import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedOuter31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteSeedDensity31
import HigherReconstruction.DiagonalBRTVActualQuartetFixedObjUniverse31
import HigherReconstruction.DiagonalBRTVHZeroIsoExactMatch31

/-! Genuine raised direct QEs at the two ends of the small
quartet. Density comes from the same fixed finite seed family,
and each Hom quasi is the actual original strict composite. -/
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


local notation "w₀" => actualQuartetFiniteWordObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "p₀" => actualQuartetFiniteProjObj31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

theorem actualQuartetFiniteRaisedCW_dense31 (Z : BoundedCoh R) :
    ∃ A : ActualQuartetFiniteCode31 F,
      Nonempty ((liftTable (actualSYReferenceSingularity31 k (R:=R)).model.dg).Match (w₀ A) Z) := by
  let E := (nativeWordCWQuasiEquiv31 k s hCW).originalHZeroEquiv31
  let cov := quartetFamilyHits_image31 E _
    (actualQuartetFiniteWordSeeds_hit31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
  obtain ⟨A,⟨i⟩⟩ := cov ⟨Z⟩
  exact ⟨A,⟨Table.originalHZeroIsoExactMatch31 _ i⟩⟩

theorem actualQuartetFiniteRaisedFold_dense31 (Z : Z2.Label F) :
    ∃ A : ActualQuartetFiniteCode31 F,
      Nonempty ((liftTable (Z2.literal (algebraMap k (P k I)) F).dg).Match (actualCohsFoldLabel31 (p₀ A)) Z) := by
  let E := actualQuartetFiniteProjectiveSeedEquiv31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn
  let cov := quartetFamilyHits_image31 E _
    (actualQuartetFiniteProjectiveSeeds_hit31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)
  obtain ⟨A,⟨i⟩⟩ := cov ⟨Z⟩
  exact ⟨A,⟨Table.originalHZeroIsoExactMatch31 _ i⟩⟩

def actualQuartetFiniteRaisedCWQE31 :=
  fixedObjRaisedOuterQE31 (C:=(actualSYReferenceSingularity31 k (R:=R)).model)
    (actualQuartetFiniteRaisedCWEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedCW_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedCW_dense31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

def actualQuartetFiniteRaisedFoldQE31 :=
  fixedObjRaisedOuterQE31 (C:=(ordinary F).model)
    (actualQuartetFiniteRaisedFoldEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFold_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedFold_dense31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualQuartetFiniteRaisedCW_dense31
#print axioms actualQuartetFiniteRaisedFold_dense31
#print axioms actualQuartetFiniteRaisedCWQE31
#print axioms actualQuartetFiniteRaisedFoldQE31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
