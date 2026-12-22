import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31
import HigherReconstruction.DiagonalBRTVCWOmegaActualCor93Transport31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeFirst31

/-! The internal native Verdier source, ordinary localization and
literal-cone criterion are no longer external inputs. The surviving
published Corollary 9.3 input names the canonical comparison from this
actual second quotient to actual SY at the very same Θ. No implication
from an arbitrary equivalence lacking the indicated normalization
readback is claimed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
open TableHomLift31 (liftTable)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "CW" => actualCW73FirstDerivedHomInvariant31 (R:=R) k
local notation "W" => nativeDerivedPerfectConeDenom31 R

theorem nativeThetaAfterPerf_of_canonical_CW93_31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (hTheta : (qAc R ⋙ qPerf31 R) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    (nativeThetaHZeroAfterPerf31 k CW).IsEquivalence := by
  letI : (W).RespectsIso := by
    rw [nativeDerivedPerfectConeDenom_agrees31]
    exact MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R)
  letI : (qPerf31 R).IsLocalization W := nativeDerivedPerfectConeDenom_localizes31 R
  have hCone : ∀ {A B : BoundedCoh R} (f : A ⟶ B),
      (W) ((qAc R).map f) ↔ nativePerfectK31 R (chainCone31 f) := by
    intro A B f
    exact nativeDerivedPerfectConeDenom_on_native31 f
  exact actualThetaAfterPerf_isEquivalence_of_CW93_31 k CW W (qPerf31 R) @hCone C hTheta

theorem nativeThetaFullFaithful_of_canonical_CW93_31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (hTheta : (qAc R ⋙ qPerf31 R) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    ActualSYThetaNativeFullFaithful31 k CW := by
  letI : (nativeThetaHZeroAfterPerf31 k CW).IsEquivalence :=
    nativeThetaAfterPerf_of_canonical_CW93_31 k C hTheta
  exact ⟨inferInstance,inferInstance⟩

def nativeWordActualSYArrow_of_canonical_CW93_31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (hTheta : (qAc R ⋙ qPerf31 R) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    (nativeWordTable31 k (nativePerfectK31 R)).Arrow (liftTable (actualSYTable31 k (R:=R))) :=
  actualSYWordNativeFirstLiftArrow31 k (nativeThetaFullFaithful_of_canonical_CW93_31 k C hTheta)

#print axioms nativeThetaAfterPerf_of_canonical_CW93_31
#print axioms nativeWordActualSYArrow_of_canonical_CW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
