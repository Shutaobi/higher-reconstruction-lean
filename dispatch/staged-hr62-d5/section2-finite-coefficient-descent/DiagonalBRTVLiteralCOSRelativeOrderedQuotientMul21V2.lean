import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientMulFamily21

/-! The nested native liftQ on the same two ordered quotient
arguments. Both representative rules and the exact product of two
representatives retain outer slots i,r and total degree n+m. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular

section NativeOuterLift
variable {R A B : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private def relCOSNativeOuterLift21 (U : Submodule R A) (P : Submodule R U)
    (f : U →ₗ[R] B) (hf : P ≤ LinearMap.ker f) : (↥U ⧸ P) →ₗ[R] B :=
  P.liftQ f hf

private theorem relCOSNativeOuterLift_mk21 (U : Submodule R A) (P : Submodule R U)
    (f : U →ₗ[R] B) (hf : P ≤ LinearMap.ker f) (x : U) :
    relCOSNativeOuterLift21 U P f hf (P.mkQ x) = f x := by
  rw [relCOSNativeOuterLift21, Submodule.mkQ_apply, Submodule.liftQ_apply]
end NativeOuterLift

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

abbrev relativeCOSOrderedQuotientMul21 (i j r : Slot.{0}) (n m : ℤ) :=
  relCOSNativeOuterLift21 (relativeOrderedPositiveWordSupport21 S K i j n)
    (relativeCOSOrderedKernelSpan21 S K i j n)
    (relativeCOSOrderedQuotientRightFamily21 S K i j r n m)
    (relativeCOSOrderedQuotientRightFamily_span_le_ker21 S K i j r n m)

theorem relativeCOSOrderedQuotientMul_mkLeft21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : ↥(relativeOrderedPositiveWordSupport21 S K j r m) ⧸ relativeCOSOrderedKernelSpan21 S K j r m) :
    relativeCOSOrderedQuotientMul21 S K i j r n m
      ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ x) y =
      relativeCOSOrderedQuotientRight21 S K i j r n m x y := by
  have h := relCOSNativeOuterLift_mk21 (relativeOrderedPositiveWordSupport21 S K i j n)
    (relativeCOSOrderedKernelSpan21 S K i j n)
    (relativeCOSOrderedQuotientRightFamily21 S K i j r n m)
    (relativeCOSOrderedQuotientRightFamily_span_le_ker21 S K i j r n m) x
  exact congrArg (fun f => f y) h

theorem relativeCOSOrderedQuotientMul_mkRight21 (i j r : Slot.{0}) (n m : ℤ)
    (x : ↥(relativeOrderedPositiveWordSupport21 S K i j n) ⧸ relativeCOSOrderedKernelSpan21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeCOSOrderedQuotientMul21 S K i j r n m x
      ((relativeCOSOrderedKernelSpan21 S K j r m).mkQ y) =
      relativeCOSOrderedQuotientLeft21 S K i j r n m y x := by
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective (relativeCOSOrderedKernelSpan21 S K i j n) x
  rw [relativeCOSOrderedQuotientMul_mkLeft21, relativeCOSOrderedQuotientRight_mk21,
    relativeCOSOrderedQuotientLeft_mk21]

theorem relativeCOSOrderedQuotientMul_mk_mk21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeCOSOrderedQuotientMul21 S K i j r n m
      ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ x)
      ((relativeCOSOrderedKernelSpan21 S K j r m).mkQ y) =
      (relativeCOSOrderedKernelSpan21 S K i r (n+m)).mkQ
        (relativeOrderedPositiveWordMul21 S K i j r n m x y) := by
  rw [relativeCOSOrderedQuotientMul_mkLeft21, relativeCOSOrderedQuotientRight_mk21]

#print axioms relativeCOSOrderedQuotientMul21
#print axioms relativeCOSOrderedQuotientMul_mkLeft21
#print axioms relativeCOSOrderedQuotientMul_mkRight21
#print axioms relativeCOSOrderedQuotientMul_mk_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
