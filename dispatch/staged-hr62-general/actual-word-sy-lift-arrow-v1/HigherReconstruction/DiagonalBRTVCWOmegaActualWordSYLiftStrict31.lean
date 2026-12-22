import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYEvaluator31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! The very same actual dg evaluator packaged in the same-Hom-universe
interface used by the project. This is only a ULift wrapper, not a
different singularity model or an all-degree quasi theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh BoundedQuotient PointRecovery.Morita
open TableHomLift31 (liftCochain liftTable componentEquiv)
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "K" => nativePerfectK31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "W" => nativeWordTable31 k K

def actualSYWordLiftStrict31 : Table.StrictConeFunctor31 W (liftTable SY) id where
  map A B :=
    ⟨fun n => (componentEquiv ((SY).hom A B) n).toLinearMap.comp
      (actualSYWordEval31 k hCW A B n),fun q x =>
      congrArg ULift.up (actualSYWordEval_d31 k hCW q x)⟩
  unit A := congrArg ULift.up
    ((actualSYWordEval_zero31 k hCW 0 (idHom A)).trans (actualSYWordTarget_id31 k hCW A))
  comp := by
    intro A B C p q n e y x
    exact congrArg ULift.up (actualSYWordEval_mul31 k hCW e y x)

theorem actualSYWordLiftStrict_apply31 (A B : BoundedCoh R) (n : ℤ) (z : Word k K A B n) :
    ((actualSYWordLiftStrict31 k hCW).map A B).app n z =
      ULift.up (actualSYWordEval31 k hCW A B n z) := rfl

theorem actualSYWordLiftStrict_epsilon31 (A : BoundedCoh R) (hA : K A) :
    ((actualSYWordLiftStrict31 k hCW).map A A).app (-1) (epsilonWord31 k K A hA) =
      ULift.up (actualSYNativePerfectEpsilon31 k hCW A hA) :=
  congrArg ULift.up (actualSYWordEval_epsilon31 k hCW A hA)

#print axioms actualSYWordLiftStrict31
#print axioms actualSYWordLiftStrict_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
