import HigherReconstruction.DiagonalBRTVActualQuartetSmallLiteralCokerNaturality31
import HigherReconstruction.DiagonalBRTVLiteralAmbientScalarCoker31

/-! The ordinary small η carries the actual ambient scalar matrix to
multiplication by π of that scalar on the same canonical Coker stalk. -/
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


def actualQuartetSmallAmbientScalarNaturality31 (A : Z2.Label F) (p : P k I) :=
  let T := (actualSYReferenceSingularity31 k (R:=R)).coh
  let X : Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨A⟩
  let η := actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
  let z := literalAmbientScalarClosed31 (algebraMap k (P k I)) A p
  (actualQuartetSmallLiteralCokerNaturality31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn z).trans
    (congrArg (fun f => η.hom.app X ≫ T.fromMap (M:=s.entryCok A.down) (N:=s.entryCok A.down) f)
      (s.onLiteralAmbientScalarCoker31 A p))

#print axioms actualQuartetSmallAmbientScalarNaturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
