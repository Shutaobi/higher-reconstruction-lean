import HigherReconstruction.HR67GZNativeHZeroCycleCoordinates
import HigherReconstruction.HR67HZeroQuotientCoordinates

/-! The original E source and its original degree-zero boundary quotient. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q)
def nativeGZHZeroEquiv :
    (whole (nativeGZSourcePC E)).H 0 ≃ₗ[k] (hZeroAlgebra E).T :=
  slotBoundaryQuotientEquiv
    (V := (whole (nativeGZSourcePC E)).Z 0) (W := ZeroArray k q)
    ((whole (nativeGZSourcePC E)).Bd 0) (boundariesZero E) (nativeGZZeroCycleEquiv E)
    (nativeGZZeroBoundary_image E)

theorem nativeGZHZeroEquiv_class (z : (whole (nativeGZSourcePC E)).Z 0) :
    nativeGZHZeroEquiv E (Submodule.Quotient.mk z) =
      (boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val)) :=
  slotBoundaryQuotientEquiv_mk
    (V := (whole (nativeGZSourcePC E)).Z 0) (W := ZeroArray k q)
    ((whole (nativeGZSourcePC E)).Bd 0) (boundariesZero E) (nativeGZZeroCycleEquiv E)
    (nativeGZZeroBoundary_image E) z

#print axioms nativeGZHZeroEquiv
#print axioms nativeGZHZeroEquiv_class
end HigherReconstruction.PCDual.GZ.Literal
end
