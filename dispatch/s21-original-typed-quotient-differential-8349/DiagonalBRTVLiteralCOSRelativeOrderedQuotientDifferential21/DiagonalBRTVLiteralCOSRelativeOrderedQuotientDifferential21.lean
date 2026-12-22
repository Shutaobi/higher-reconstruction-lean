import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedCoefficientDifferentialActualSpan21
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The filtered coefficient derivative descends through the original
two ordered relation spans, on the same typed n and n+1 quotients.
The lift is the native Submodule lift, not conjugation by a graded
equivalence. No square-zero or Leibniz assertion is part of this file. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

section NativeSpanLift
variable {R A B : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private def relCOSOrderedNativeSpanDifferential21
    (P : Submodule R A) (Q : Submodule R B) (f : A →ₗ[R] B) (h : P ≤ Q.comap f) :
    (A ⧸ P) →ₗ[R] (B ⧸ Q) :=
  P.liftQ (Q.mkQ.comp f) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change Q.mkQ (f x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h hx)

private theorem relCOSOrderedNativeSpanDifferential_mkQ21
    (P : Submodule R A) (Q : Submodule R B) (f : A →ₗ[R] B) (h : P ≤ Q.comap f) (x : A) :
    relCOSOrderedNativeSpanDifferential21 P Q f h (P.mkQ x) = Q.mkQ (f x) := by
  rw [relCOSOrderedNativeSpanDifferential21, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply]
end NativeSpanLift

variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
variable {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)

def relativeCOSOrderedQuotientDifferential21 (i j : Slot.{0}) (n : ℤ) :
    RelativeCOSOrderedWordQuotient21 S K i j n →ₗ[K]
      RelativeCOSOrderedWordQuotient21 S K i j (n+1) :=
  relCOSOrderedNativeSpanDifferential21 (relativeCOSOrderedKernelSpan21 S K i j n)
    (relativeCOSOrderedKernelSpan21 S K i j (n+1))
    (relativeCOSOrderedCoefficientDifferential21 S m i j n)
    (relativeCOSOrderedCoefficientDifferential_actualSpan21 S st i j n)

theorem relativeCOSOrderedQuotientDifferential_mkQ21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeCOSOrderedQuotientDifferential21 S st i j n
        ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ v) =
      (relativeCOSOrderedKernelSpan21 S K i j (n+1)).mkQ
        (relativeCOSOrderedCoefficientDifferential21 S m i j n v) :=
  relCOSOrderedNativeSpanDifferential_mkQ21 (relativeCOSOrderedKernelSpan21 S K i j n)
    (relativeCOSOrderedKernelSpan21 S K i j (n+1))
    (relativeCOSOrderedCoefficientDifferential21 S m i j n)
    (relativeCOSOrderedCoefficientDifferential_actualSpan21 S st i j n) v

theorem relativeCOSOrderedQuotientDifferential_mk_muRead21 (i j : Slot.{0}) (n : ℤ)
    (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeCOSOrderedQuotientDifferential21 S st i j n
        ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ v) =
      relativeCOSOrderedRawDetector_quotLift21 S K i j (n+1)
        (relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
          ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val))) :=
  (relativeCOSOrderedQuotientDifferential_mkQ21 S st i j n v).trans
    ((relativeCOSOrderedCoefficientDifferential_mkQ21 S m i j n v).trans
      (relativeCOSOrderedRawDetector_quotLift_mk21 S K i j (n+1) _).symm)

#print axioms relativeCOSOrderedQuotientDifferential21
#print axioms relativeCOSOrderedQuotientDifferential_mkQ21
#print axioms relativeCOSOrderedQuotientDifferential_mk_muRead21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
