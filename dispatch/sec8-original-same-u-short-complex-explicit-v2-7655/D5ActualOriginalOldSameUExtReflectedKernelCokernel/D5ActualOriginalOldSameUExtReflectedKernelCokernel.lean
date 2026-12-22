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

def nativeD5OriginalOldSameUExtReflectedShortComplex
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0) :
    ShortComplex (independentOldRawScheme K).Modules :=
  NativeActualModuleSelfExtension.asShortComplex
    (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed)

def nativeD5OriginalOldSameUExtReflectedShortComplex_kernel
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0) :
    let S : ShortComplex (independentOldRawScheme K).Modules :=
      nativeD5OriginalOldSameUExtReflectedShortComplex K U c closed
    IsLimit (KernelFork.ofι S.f S.zero) :=
  NativeActualModuleSelfExtension.kernelForkIsLimit
    (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed)

def nativeD5OriginalOldSameUExtReflectedShortComplex_cokernel
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0) :
    let S : ShortComplex (independentOldRawScheme K).Modules :=
      nativeD5OriginalOldSameUExtReflectedShortComplex K U c closed
    IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  NativeActualModuleSelfExtension.cokernelCoforkIsColimit
    (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed)

#print axioms nativeD5OriginalOldSameUExtReflectedShortComplex
#print axioms nativeD5OriginalOldSameUExtReflectedShortComplex_kernel
#print axioms nativeD5OriginalOldSameUExtReflectedShortComplex_cokernel
end HigherReconstruction.D5ActualAffine
end
