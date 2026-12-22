import HigherReconstruction.DiagonalBRTVActualQuartetFiniteShrinkInputs31
import HigherReconstruction.DiagonalBRTVActualQuartetShrinkRaisedInterior31
import HigherReconstruction.DiagonalBRTVActualQuartetFixedObjUniverse31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteCommonSeedMatch31

/-! The two interior direct QEs use the actual raw comparison
squares and lift the exact common-seed Match across the image
inclusion. Both endpoints are Hom-lifts of explicit small tables. -/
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


local notation "D₀" => actualQuartetFiniteShrinkInputs31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "w₀" => actualQuartetFiniteWordObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "p₀" => actualQuartetFiniteProjObj31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

abbrev actualQuartetFiniteRaisedWordEdge31 :=
  raiseStrictFunctor31 ((D₀).shrunkWordEdge31)
abbrev actualQuartetFiniteRaisedProjectiveEdge31 :=
  raiseStrictFunctor31 ((D₀).shrunkProjectiveEdge31)

theorem actualQuartetFiniteRaisedWord_quasi31 (A B : ActualQuartetFiniteCode31 F) :
    DiagonalTower.Quasi ((actualQuartetFiniteRaisedWordEdge31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).map A B) := by
  let e := nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK
  let hq := actualQuartetFiniteSmallLiftedIncl_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  exact (D₀).raisedShrunkWord_quasi31 A B (e.toEmbedding.arrow.quasi (w₀ A) (w₀ B))
    (hq .word A B) (hq .common (Sum.inl A) (Sum.inl B))

theorem actualQuartetFiniteRaisedProjective_quasi31 (A B : ActualQuartetFiniteCode31 F) :
    DiagonalTower.Quasi ((actualQuartetFiniteRaisedProjectiveEdge31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).map A B) := by
  let e := nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK
  let hq := actualQuartetFiniteSmallLiftedIncl_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  exact (D₀).raisedShrunkProjective_quasi31 A B (e.toEmbedding.arrow.quasi (p₀ A) (p₀ B))
    (hq .projective A B) (hq .common (Sum.inr A) (Sum.inr B))

def actualQuartetFiniteCommonShrunkMatch31 (A : ActualQuartetFiniteCode31 F) :
    Nonempty ((liftTable ((D₀).shrunkTable31 .common)).Match (Sum.inl A) (Sum.inr A)) := by
  let m := actualQuartetFiniteCommonSeedMatch31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A
  let raw : ((D₀).tab .common).Match (Sum.inl A) (Sum.inr A) :=
    ⟨m.f,m.g,m.gf,m.fg⟩
  exact strictMatch_pullback31 ((D₀).shrunkLiftedInclStrict31 .common)
    (actualQuartetFiniteSmallLiftedIncl_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn .common) raw

theorem actualQuartetFiniteRaisedWord_dense31 (B : ActualQuartetFiniteIndex31 F .common) :
    ∃ A : ActualQuartetFiniteCode31 F, Nonempty ((liftTable ((D₀).shrunkTable31 .common)).Match (Sum.inl A) B) := by
  change ActualQuartetFiniteCode31 F ⊕ ActualQuartetFiniteCode31 F at B
  cases B with
  | inl A => exact ⟨A,⟨Table.Match.refl _ _⟩⟩
  | inr A => exact ⟨A,actualQuartetFiniteCommonShrunkMatch31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A⟩

theorem actualQuartetFiniteRaisedProjective_dense31 (B : ActualQuartetFiniteIndex31 F .common) :
    ∃ A : ActualQuartetFiniteCode31 F, Nonempty ((liftTable ((D₀).shrunkTable31 .common)).Match (Sum.inr A) B) := by
  change ActualQuartetFiniteCode31 F ⊕ ActualQuartetFiniteCode31 F at B
  cases B with
  | inl A =>
    obtain ⟨m⟩ := actualQuartetFiniteCommonShrunkMatch31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A
    exact ⟨A,⟨m.rev⟩⟩
  | inr A => exact ⟨A,⟨Table.Match.refl _ _⟩⟩

def actualQuartetFiniteRaisedWordQE31 :=
  fixedObjRaisedInnerQE31
    (actualQuartetFiniteRaisedWordEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWord_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedWord_dense31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

def actualQuartetFiniteRaisedProjectiveQE31 :=
  fixedObjRaisedInnerQE31
    (actualQuartetFiniteRaisedProjectiveEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjective_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (actualQuartetFiniteRaisedProjective_dense31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualQuartetFiniteRaisedWord_quasi31
#print axioms actualQuartetFiniteRaisedProjective_quasi31
#print axioms actualQuartetFiniteCommonShrunkMatch31
#print axioms actualQuartetFiniteRaisedWordQE31
#print axioms actualQuartetFiniteRaisedProjectiveQE31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
