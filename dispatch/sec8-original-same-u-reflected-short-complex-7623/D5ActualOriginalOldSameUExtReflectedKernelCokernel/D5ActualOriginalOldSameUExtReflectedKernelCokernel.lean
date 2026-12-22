import D5ActualModuleSelfExtensionKernelCokernel
import D5ActualOriginalOldSameUExtReflectedAnchoredQuotient

/-! The short complex and its two universal properties on the
actual original old model for the given closed cocycle. The
inclusion and quotient here are those of the reflected extension. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)

def nativeD5OriginalOldSameUExtReflectedShortComplex :
    ShortComplex (independentOldRawScheme K).Modules :=
  (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).asShortComplex

def nativeD5OriginalOldSameUExtReflectedShortComplex_kernel :
    let S := nativeD5OriginalOldSameUExtReflectedShortComplex K U c closed
    IsLimit (KernelFork.ofι S.f S.zero) :=
  (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).kernelForkIsLimit

def nativeD5OriginalOldSameUExtReflectedShortComplex_cokernel :
    let S := nativeD5OriginalOldSameUExtReflectedShortComplex K U c closed
    IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).cokernelCoforkIsColimit

#print axioms nativeD5OriginalOldSameUExtReflectedShortComplex
#print axioms nativeD5OriginalOldSameUExtReflectedShortComplex_kernel
#print axioms nativeD5OriginalOldSameUExtReflectedShortComplex_cokernel
end HigherReconstruction.D5ActualAffine
end
