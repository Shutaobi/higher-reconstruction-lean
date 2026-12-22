import HigherReconstruction.DiagonalBRTVActualQuartetFiniteRaisedInnerQE31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteSeedDensity31
import HigherReconstruction.DiagonalBRTVHZeroIsoExactMatch31

/-! Exact raised small-to-original verticals at the three
intermediate models. Their maps are the linear inclusions of the
evaluated small support, not comparison choices on cohomology. -/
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
local notation "b₀" => actualQuartetFiniteCommonObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

abbrev actualQuartetFiniteRaisedCategory31 (v : QuartetShrinkVertex31) :=
  liftHomCategory31 (fixedQuartetObjUniverse31 ((D₀).shrunkTable31 v))
local notation "L₀" => actualQuartetFiniteRaisedCategory31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

def actualQuartetFiniteWordVerticalStrict31 :
    Table.StrictConeFunctor31 (L₀ .word).dg (nativeWordCWSourceModel31 k R).dg (fun A => w₀ A.down) where
  map A B := (D₀).shrunkLiftedIncl31 .word A.down B.down
  unit A := ((D₀).shrunkLiftedInclStrict31 .word).unit A.down
  comp e x y := ((D₀).shrunkLiftedInclStrict31 .word).comp e x y

def actualQuartetFiniteCommonVerticalStrict31 :
    Table.StrictConeFunctor31 (L₀ .common).dg Q.dg (fun A => b₀ A.down) where
  map A B := (D₀).shrunkLiftedIncl31 .common A.down B.down
  unit A := ((D₀).shrunkLiftedInclStrict31 .common).unit A.down
  comp e x y := ((D₀).shrunkLiftedInclStrict31 .common).comp e x y

def actualQuartetFiniteProjectiveVerticalStrict31 :
    Table.StrictConeFunctor31 (L₀ .projective).dg Q₂.dg (fun A => p₀ A.down) where
  map A B := (D₀).shrunkLiftedIncl31 .projective A.down B.down
  unit A := ((D₀).shrunkLiftedInclStrict31 .projective).unit A.down
  comp e x y := ((D₀).shrunkLiftedInclStrict31 .projective).comp e x y

def actualQuartetFiniteWordVerticalQE31 :=
  strictActualQuasiEquiv31 (actualQuartetFiniteWordVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (fun A B => actualQuartetFiniteSmallLiftedIncl_quasi31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn .word A.down B.down) (by
    intro Y
    obtain ⟨a,⟨i⟩⟩ :=
      actualQuartetFiniteWordSeeds_hit31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn ⟨Y⟩
    exact ⟨ULift.up a,⟨Table.originalHZeroIsoExactMatch31 _ i⟩⟩)

def actualQuartetFiniteCommonVerticalQE31 :=
  strictActualQuasiEquiv31 (actualQuartetFiniteCommonVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (fun A B => actualQuartetFiniteSmallLiftedIncl_quasi31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn .common A.down B.down) (by
    intro Y
    obtain ⟨a,⟨i⟩⟩ :=
      actualQuartetFiniteCommonSeeds_hit31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn ⟨Y⟩
    exact ⟨ULift.up (Sum.inr a),⟨Table.originalHZeroIsoExactMatch31 _ i⟩⟩)

def actualQuartetFiniteProjectiveVerticalQE31 :=
  strictActualQuasiEquiv31 (actualQuartetFiniteProjectiveVerticalStrict31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
    (fun A B => actualQuartetFiniteSmallLiftedIncl_quasi31
      s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn .projective A.down B.down) (by
    intro Y
    obtain ⟨a,⟨i⟩⟩ :=
      actualQuartetFiniteProjectiveSeeds_hit31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn ⟨Y⟩
    exact ⟨ULift.up a,⟨Table.originalHZeroIsoExactMatch31 _ i⟩⟩)

#print axioms actualQuartetFiniteWordVerticalQE31
#print axioms actualQuartetFiniteCommonVerticalQE31
#print axioms actualQuartetFiniteProjectiveVerticalQE31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
