import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRawTables31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteShrinkInputs31
import HigherReconstruction.DiagonalBRTVActualQuartetRaiseStrict31

/-! Restrict the two *actual outer* maps to the exact finite
families and precompose with the original small-image inclusion.
Both targets stay the literal Hom-lifts of their old small tables. -/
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
local notation "D₀" => actualQuartetFiniteShrinkInputs31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

def actualQuartetFiniteRawCWEdge31 :
    Table.StrictConeFunctor31 (T₀ .word)
      (liftTable (actualSYReferenceSingularity31 k (R:=R)).model.dg) w₀ where
  map A B := (nativeWordCWQuasiEquiv31 k s hCW).toEmbedding.arrow.f (w₀ A) (w₀ B)
  unit A := (nativeWordCWQuasiEquiv31 k s hCW).toEmbedding.arrow.one (w₀ A)
  comp := by
    intro A B C p q n e x y
    exact (nativeWordCWQuasiEquiv31 k s hCW).toEmbedding.arrow.mul
      (a:=w₀ A) (b:=w₀ B) (c:=w₀ C) e x y

private abbrev actualQuartetFiniteFoldBoundQE31 :=
  actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_directCoker31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn
local notation "F₀" => actualQuartetFiniteFoldBoundQE31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

def actualQuartetFiniteRawFoldEdge31 :
    Table.StrictConeFunctor31 (T₀ .projective)
      (liftTable (Z2.literal (algebraMap k (P k I)) F).dg)
      (fun A => actualCohsFoldLabel31 (p₀ A)) where
  map A B := (F₀).toEmbedding.arrow.f (p₀ A) (p₀ B)
  unit A := (F₀).toEmbedding.arrow.one (p₀ A)
  comp := by
    intro A B C p q n e x y
    exact (F₀).toEmbedding.arrow.mul (a:=p₀ A) (b:=p₀ B) (c:=p₀ C) e x y

abbrev actualQuartetFiniteRaisedCWEdge31 :=
  strictCompose31 (actualQuartetFiniteRawCWEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    ((D₀).shrunkLiftedInclStrict31 .word)

abbrev actualQuartetFiniteRaisedFoldEdge31 :=
  strictCompose31 (actualQuartetFiniteRawFoldEdge31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    ((D₀).shrunkLiftedInclStrict31 .projective)

theorem actualQuartetFiniteRaisedCW_quasi31 (A B : ActualQuartetFiniteIndex31 F .word) :
    DiagonalTower.Quasi ((actualQuartetFiniteRaisedCWEdge31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).map A B) :=
  ((nativeWordCWQuasiEquiv31 k s hCW).toEmbedding.arrow.quasi (w₀ A) (w₀ B)).comp
    (actualQuartetFiniteSmallLiftedIncl_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn .word A B)

theorem actualQuartetFiniteRaisedFold_quasi31 (A B : ActualQuartetFiniteIndex31 F .projective) :
    DiagonalTower.Quasi ((actualQuartetFiniteRaisedFoldEdge31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).map A B) :=
  ((F₀).toEmbedding.arrow.quasi (p₀ A) (p₀ B)).comp
    (actualQuartetFiniteSmallLiftedIncl_quasi31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn .projective A B)

#print axioms actualQuartetFiniteRawCWEdge31
#print axioms actualQuartetFiniteRawFoldEdge31
#print axioms actualQuartetFiniteRaisedCW_quasi31
#print axioms actualQuartetFiniteRaisedFold_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
