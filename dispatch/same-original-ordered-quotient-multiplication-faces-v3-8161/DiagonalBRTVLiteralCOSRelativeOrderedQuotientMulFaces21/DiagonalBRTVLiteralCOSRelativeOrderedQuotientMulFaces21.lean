import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedKernelSpanBilinear21
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Fix either actual supported word coefficient and descend 8036
multiplication in the other argument by the original explicit relation
span. The only zero test is the native Submodule quotient rule. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular

section NativeFaceLift
variable {R A B : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private def relCOSNativeQuotientFace21 (U : Submodule R A) (W : Submodule R B)
    (P : Submodule R U) (Q : Submodule R W) (f : U →ₗ[R] W) (hf : P ≤ Q.comap f) :
    (↥U ⧸ P) →ₗ[R] (↥W ⧸ Q) := by
  let g := Q.mkQ.comp f
  have hg : P ≤ LinearMap.ker g := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change Q.mkQ (f x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hf hx
  exact P.liftQ g hg

private theorem relCOSNativeQuotientFace_mk21 (U : Submodule R A) (W : Submodule R B)
    (P : Submodule R U) (Q : Submodule R W) (f : U →ₗ[R] W) (hf : P ≤ Q.comap f)
    (x : U) :
    relCOSNativeQuotientFace21 U W P Q f hf (P.mkQ x) = Q.mkQ (f x) := by
  rw [relCOSNativeQuotientFace21, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
end NativeFaceLift

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedQuotientRight21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n) :
    (↥(relativeOrderedPositiveWordSupport21 S K j r m) ⧸ relativeCOSOrderedKernelSpan21 S K j r m) →ₗ[K]
      (↥(relativeOrderedPositiveWordSupport21 S K i r (n+m)) ⧸ relativeCOSOrderedKernelSpan21 S K i r (n+m)) := by
  let U := relativeOrderedPositiveWordSupport21 S K j r m
  let W := relativeOrderedPositiveWordSupport21 S K i r (n+m)
  let P : Submodule K ↥U := relativeCOSOrderedKernelSpan21 S K j r m
  let Q : Submodule K ↥W := relativeCOSOrderedKernelSpan21 S K i r (n+m)
  let L : ↥U →ₗ[K] ↥W := relativeCOSOrderedWordLeftMulLinear21 S K i j r n m x
  have hL : P ≤ Q.comap L := by
    intro y hy
    exact relativeCOSOrderedKernelSpan_mulLeft21 S K i j r n m x hy
  exact relCOSNativeQuotientFace21 U W P Q L hL

def relativeCOSOrderedQuotientLeft21 (i j r : Slot.{0}) (n m : ℤ)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    (↥(relativeOrderedPositiveWordSupport21 S K i j n) ⧸ relativeCOSOrderedKernelSpan21 S K i j n) →ₗ[K]
      (↥(relativeOrderedPositiveWordSupport21 S K i r (n+m)) ⧸ relativeCOSOrderedKernelSpan21 S K i r (n+m)) := by
  let U := relativeOrderedPositiveWordSupport21 S K i j n
  let W := relativeOrderedPositiveWordSupport21 S K i r (n+m)
  let P : Submodule K ↥U := relativeCOSOrderedKernelSpan21 S K i j n
  let Q : Submodule K ↥W := relativeCOSOrderedKernelSpan21 S K i r (n+m)
  let R : ↥U →ₗ[K] ↥W := relativeCOSOrderedWordRightMulLinear21 S K i j r n m y
  have hR : P ≤ Q.comap R := by
    intro x hx
    exact relativeCOSOrderedKernelSpan_mulRight21 S K i j r n m hx y
  exact relCOSNativeQuotientFace21 U W P Q R hR

theorem relativeCOSOrderedQuotientRight_mk21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeCOSOrderedQuotientRight21 S K i j r n m x
      ((relativeCOSOrderedKernelSpan21 S K j r m).mkQ y) =
      (relativeCOSOrderedKernelSpan21 S K i r (n+m)).mkQ
        (relativeOrderedPositiveWordMul21 S K i j r n m x y) := by
  rw [relativeCOSOrderedQuotientRight21, relCOSNativeQuotientFace_mk21]
  rfl

theorem relativeCOSOrderedQuotientLeft_mk21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeCOSOrderedQuotientLeft21 S K i j r n m y
      ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ x) =
      (relativeCOSOrderedKernelSpan21 S K i r (n+m)).mkQ
        (relativeOrderedPositiveWordMul21 S K i j r n m x y) := by
  rw [relativeCOSOrderedQuotientLeft21, relCOSNativeQuotientFace_mk21]
  rfl

#print axioms relativeCOSOrderedQuotientRight21
#print axioms relativeCOSOrderedQuotientLeft21
#print axioms relativeCOSOrderedQuotientRight_mk21
#print axioms relativeCOSOrderedQuotientLeft_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
