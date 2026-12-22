import HigherReconstruction.DiagonalBRTVCWActualCW73FirstDerived31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYLiftArrow31

/-! Specialize the actual native word evaluator to the explicitly
proved native first-derived witness. The full graded arrow still
requires the distinct, exact second Θ full-faithfulness input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh BoundedQuotient PointRecovery.Morita
open TableHomLift31 (liftTable)
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "CW" => actualCW73FirstDerivedHomInvariant31 (R:=R) k
local notation "K" => nativePerfectK31 R
local notation "W" => nativeWordTable31 k K
local notation "S" => actualSYTable31 k (R:=R)

def actualSYWordNativeFirstLiftStrict31 : Table.StrictConeFunctor31 W (liftTable S) id :=
  actualSYWordLiftStrict31 k CW

theorem actualSYWordNativeFirstLift_epsilon31 (A : BoundedCoh R) (hA : K A) :
    ((actualSYWordNativeFirstLiftStrict31 k).map A A).app (-1) (epsilonWord31 k K A hA) =
      ULift.up (actualSYNativePerfectEpsilon31 k CW A hA) :=
  actualSYWordLiftStrict_epsilon31 k CW A hA

def actualSYWordNativeFirstLiftArrow31 (hΘ : ActualSYThetaNativeFullFaithful31 k CW) :
    (W).Arrow (liftTable S) :=
  actualSYWordLiftArrow31 k CW hΘ

#print axioms actualSYWordNativeFirstLiftStrict31
#print axioms actualSYWordNativeFirstLift_epsilon31
#print axioms actualSYWordNativeFirstLiftArrow31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
