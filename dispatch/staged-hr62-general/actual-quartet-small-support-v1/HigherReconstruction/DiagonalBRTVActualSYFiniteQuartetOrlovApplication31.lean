import HigherReconstruction.DiagonalBRTVActualQuartetSmallCokerEta31
import HigherReconstruction.DiagonalBRTVActualSYCokerDGRouteNormalization31

/-! Consume the exact frozen BRTV application interface with the
same small τ and its canonical η. The Coker equivalence follows
from the H⁰ of this very dg Route, not another named comparison.
An arbitrary original enhancement is still a separate interface. -/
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


local notation "τ₀" => actualSYCokerSmallRouteViaFiniteQuartet31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

def actualSYFiniteQuartetNormalization31 : actualSYCokerDGRouteNormalization31 k s a (τ₀) :=
  actualQuartetSmallCokerEta31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

local notation "η₀" => actualSYFiniteQuartetNormalization31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn

def actualSYFiniteQuartetOrlov31 :
    Orlov s (actualSYReferenceSingularity31 k (R:=R)) (ordinary F) :=
  actualSYOrlovOfCokerDGRoute31 k s (τ₀)

theorem actualSYFiniteQuartetOrlov_entry31 :
    (actualSYFiniteQuartetOrlov31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).Entry :=
  actualSYOrlovOfCokerDGRoute_entry31 k s a (τ₀) (η₀)

theorem actualSYFiniteQuartetOrlov_coker31 :
    (actualSYFiniteQuartetOrlov31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn).Coker :=
  actualSYOrlovOfCokerDGRoute_coker31 k s a (τ₀) (η₀)

include Q Q₁ Q₂ h₁ h₂ hK hCW d hcard hObj hOn in
theorem actualSYFiniteQuartetCokerIsEquivalence31 :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence := by
  let E := (τ₀).originalHZeroEquiv31
  letI : E.functor.IsEquivalence := E.isEquivalence_functor
  exact Functor.isEquivalence_of_iso (η₀)

#print axioms actualSYFiniteQuartetNormalization31
#print axioms actualSYFiniteQuartetOrlov_entry31
#print axioms actualSYFiniteQuartetOrlov_coker31
#print axioms actualSYFiniteQuartetCokerIsEquivalence31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
