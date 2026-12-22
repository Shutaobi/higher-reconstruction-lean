import D5ActualOriginalOldSameUEndPointTupleFiniteClosed
import D5ActualOriginalOldSameUExtReflectedKernelCokernel

/-! Reflect the actual finite projection of the original closed
tuple cocycle. The middle, inclusion and quotient are precisely the
existing old reflected self-extension. No retract, splitting or
cohomology premise is needed for its ordinary kernel and cokernel. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUExt_fromPointTuple
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    NativeActualModuleSelfExtension U :=
  nativeD5OriginalOldSameUExtOrdinaryReflected K U
    (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c)
    (nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc)

def nativeD5OriginalOldSameUExt_fromPointTuple_kernel
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    let S := NativeActualModuleSelfExtension.asShortComplex
      (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc)
    IsLimit (KernelFork.ofι S.f S.zero) :=
  nativeD5OriginalOldSameUExtReflectedShortComplex_kernel K U
    (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c)
    (nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc)

def nativeD5OriginalOldSameUExt_fromPointTuple_cokernel
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    let S := NativeActualModuleSelfExtension.asShortComplex
      (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc)
    IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  nativeD5OriginalOldSameUExtReflectedShortComplex_cokernel K U
    (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c)
    (nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc)

#print axioms nativeD5OriginalOldSameUExt_fromPointTuple
#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_kernel
#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_cokernel
end HigherReconstruction.D5ActualAffine
end
