import HigherReconstruction.DiagonalBRTVActualQuartetSmallCokerEta31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! Read the actual small η square on every closed original literal arrow: its other edge is the specific induced ordinary linear map on Cok(d₁), viewed by the same canonical SY Θ. -/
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


def actualQuartetSmallLiteralCokerNaturality31 {A B : Z2.Label F}
    (z : (ordinary F).model.dg.ZMap A B 0) :=
  let η := actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨A⟩
  let Y : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨B⟩
  let f : X ⟶ Y := Table.degreeZero z
  let eq := actualSYReferenceLiteralCokerFunctor_read31 k s a z
  (η.hom.naturality f).trans (congrArg (fun t => η.hom.app X ≫ t) eq)

#print axioms actualQuartetSmallLiteralCokerNaturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
