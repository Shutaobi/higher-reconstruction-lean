import HigherReconstruction.DiagonalBRTVActualQuartetShrinkSyntax31
import HigherReconstruction.DiagonalBRTVActualQuartetFiniteSeedLabels31

/-! Reindex the actual three intermediate large tables by the
finite seed codes just chosen through the original quartet.
The common labels are the two literal images; both dg edges
retain their original homogeneous map components on those labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31 (QuartetShrinkVertex31)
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

abbrev ActualQuartetFiniteCode31 (F : P k I) := LiteralFiniteIndexFactor31 (P k I) F

def ActualQuartetFiniteIndex31 (F : P k I) : QuartetShrinkVertex31 → Type u
  | .word => ActualQuartetFiniteCode31 F
  | .projective => ActualQuartetFiniteCode31 F
  | .common => ActualQuartetFiniteCode31 F ⊕ ActualQuartetFiniteCode31 F

abbrev actualQuartetFiniteWordObj31 :=
  actualQuartetFiniteWordSeedLabel31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
abbrev actualQuartetFiniteProjObj31 :=
  actualQuartetFiniteProjectiveSeedLabel31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

def actualQuartetFiniteCommonObj31 : ActualQuartetFiniteIndex31 F .common → KoszulBounded31 F :=
  Sum.elim (fun A => nativeKoszulObj31 s (actualQuartetFiniteWordObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A))
    (fun B => (actualQuartetFiniteProjObj31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn B).val)

def actualQuartetFiniteRawTables31 : ∀ v, Table.{u,u+1,u} k (ActualQuartetFiniteIndex31 F v)
  | .word => (nativeWordTable31 k (nativePerfectK31 R)).full
      (actualQuartetFiniteWordObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)
  | .projective => Q₂.dg.full (actualQuartetFiniteProjObj31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)
  | .common => Q.dg.full (actualQuartetFiniteCommonObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

local notation "T₀" => actualQuartetFiniteRawTables31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "w₀" => actualQuartetFiniteWordObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn
local notation "p₀" => actualQuartetFiniteProjObj31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn

def actualQuartetFiniteRawWordEdge31 :
    Table.StrictConeFunctor31 (T₀ .word) (T₀ .common) Sum.inl where
  map A B := (nativeWordAllKoszulStrict31 s Q).map (w₀ A) (w₀ B)
  unit A := (nativeWordAllKoszulStrict31 s Q).unit (w₀ A)
  comp e x y := (nativeWordAllKoszulStrict31 s Q).comp e x y

def actualQuartetFiniteRawProjectiveEdge31 :
    Table.StrictConeFunctor31 (T₀ .projective) (T₀ .common) Sum.inr where
  map A B := (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map (p₀ A) (p₀ B)
  unit A := (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).unit (p₀ A)
  comp e x y := (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).comp e x y

#print axioms actualQuartetFiniteRawTables31
#print axioms actualQuartetFiniteRawWordEdge31
#print axioms actualQuartetFiniteRawProjectiveEdge31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
