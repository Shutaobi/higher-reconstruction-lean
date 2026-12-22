import D5ActualOriginalCechAllTupleModuleFiniteMorphism
import D5ActualOriginalCechPointProductFiniteDifferentialZero
import D5ActualOriginalOldSameUEndPointTuplePrimitiveDifferential

/-! The existing finite-support row, applied to the literal primitive
of the same old-U End cocycle on the actual six chart cover. This
transports its signed degree-zero equation to the row used by the
ordinary vertical gluing theorem. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : nativeD5OriginalOldSameUPointEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

def nativeD5OriginalOldSameUEnd_pointTupleFiniteCochain
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1) :
    NativeD5OriginalCechSectionSlots K (nativeD5OriginalOldSameUPointEnd K U) ⊤ 1 :=
  nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c

def nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1) :
    NativeD5OriginalCechSectionSlots K (nativeActualSchemeStalkPointProductSheaf I) ⊤ 0 :=
  nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeActualSchemeStalkPointProductSheaf I) 0
    (nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c)

theorem nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive_differential
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    nativeD5OriginalCechSectionDifferential K (nativeActualSchemeStalkPointProductSheaf I) ⊤ 0
        (nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive K U f c) =
      nativeD5OriginalCechCochainsOnMorphism K f ⊤ 1
        (nativeD5OriginalOldSameUEnd_pointTupleFiniteCochain K U c) := by
  let P := nativeActualSchemeStalkPointProductSheaf I
  let b := nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c
  calc
    _ = nativeD5OriginalCechAllTupleModuleToFiniteSlots K P 1
        (nativeD5OriginalCechPointProductDifferential K I 0 b) :=
      nativeD5OriginalCechPointProductFiniteDifferential_zero K I b
    _ = nativeD5OriginalCechAllTupleModuleToFiniteSlots K P 1
        (nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c) :=
      congrArg (fun z : NativeD5OriginalCechPointProductSlots K I 1 =>
        nativeD5OriginalCechAllTupleModuleToFiniteSlots K P 1 z)
        (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_differential K U f c hc)
    _ = _ := nativeD5OriginalCechAllTupleModuleToFiniteSlots_onMorphism K f 1 c

#print axioms nativeD5OriginalOldSameUEnd_pointTupleFiniteCochain
#print axioms nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive
#print axioms nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive_differential
end HigherReconstruction.D5ActualAffine
end
