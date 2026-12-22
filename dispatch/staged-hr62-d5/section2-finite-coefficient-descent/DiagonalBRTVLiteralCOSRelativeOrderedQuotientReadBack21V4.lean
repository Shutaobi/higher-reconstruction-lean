import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackSpan21
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Descend the same ordered read-back through its native quotient. The
generic submodule lift elaborates before either large concrete carrier
is substituted; the original checked span theorem is a separate input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular

section NativeSubmoduleReadBack
variable {R A B : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private def relCOSNativeReadBackLift21 (U : Submodule R A) (V : Submodule R B)
    (P : Submodule R U) (f : U →ₗ[R] V) (hf : P ≤ LinearMap.ker f) :
    (↥U ⧸ P) →ₗ[R] V :=
  P.liftQ f hf

private theorem relCOSNativeReadBackLift_mk21 (U : Submodule R A) (V : Submodule R B)
    (P : Submodule R U) (f : U →ₗ[R] V) (hf : P ≤ LinearMap.ker f) (x : U) :
    relCOSNativeReadBackLift21 U V P f hf (P.mkQ x) = f x := by
  rw [relCOSNativeReadBackLift21, Submodule.mkQ_apply, Submodule.liftQ_apply]
end NativeSubmoduleReadBack

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

abbrev RelativeCOSOrderedWordQuotient21 (i j : Slot.{0}) (n : ℤ) :=
    ↥(relativeOrderedPositiveWordSupport21 S K i j n) ⧸
      relativeCOSOrderedKernelSpan21 S K i j n

abbrev relativeCOSOrderedQuotientReadBack21 (i j : Slot.{0}) (n : ℤ) :=
  relCOSNativeReadBackLift21
    (relativeOrderedPositiveWordSupport21 S K i j n)
    (relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n)
    (relativeCOSOrderedKernelSpan21 S K i j n)
    (relativeCOSOrderedPositiveReadBack21 S K i j n)
    (relativeCOSOrderedReadBack_span_le_ker21 S K i j n)

theorem relativeCOSOrderedQuotientReadBack_mk21 (i j : Slot.{0}) (n : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeCOSOrderedQuotientReadBack21 S K i j n
      ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ x) =
      relativeCOSOrderedPositiveReadBack21 S K i j n x :=
  relCOSNativeReadBackLift_mk21
    (relativeOrderedPositiveWordSupport21 S K i j n)
    (relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n)
    (relativeCOSOrderedKernelSpan21 S K i j n)
    (relativeCOSOrderedPositiveReadBack21 S K i j n)
    (relativeCOSOrderedReadBack_span_le_ker21 S K i j n) x

#print axioms relativeCOSOrderedQuotientReadBack21
#print axioms relativeCOSOrderedQuotientReadBack_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
