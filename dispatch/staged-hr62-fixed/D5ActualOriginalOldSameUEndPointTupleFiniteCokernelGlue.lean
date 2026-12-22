import D5ActualOriginalOldSameUEndPointTupleFinitePrimitive
import D5ActualOriginalOldSameUEndPointTupleCokernelOverlap
import D5ActualOriginalCechPrimitiveVerticalGlue

/-! Glue exactly the quotient singleton sections of the point-product
primitive, by the actual original finite-row gluing theorem. The
global section lands in the literal first cokernel of the same End
map, not in a replacement cohomology or resolution. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : nativeD5OriginalOldSameUPointEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

theorem nativeD5OriginalOldSameUEnd_pointTupleFiniteCokernel_read
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1) :
    nativeD5OriginalCechAllTupleModuleToFiniteSlots K (cokernel f) 0
        (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelSlot K U f c) =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π f) ⊤ 0
        (nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive K U f c) :=
  nativeD5OriginalCechAllTupleModuleToFiniteSlots_onMorphism K (cokernel.π f) 0
    (nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c)

theorem nativeD5OriginalOldSameUEnd_pointTupleFiniteCokernel_glue
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    ∃! z : chartSections (⊤ : (literalSixChartScheme K).Opens) (cokernel f),
      nativeD5OriginalCechSectionAugmentation K (cokernel f) ⊤ z =
        nativeD5OriginalCechAllTupleModuleToFiniteSlots K (cokernel f) 0
          (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelSlot K U f c) := by
  rw [nativeD5OriginalOldSameUEnd_pointTupleFiniteCokernel_read K U f c]
  exact nativeD5OriginalCechPrimitiveVerticalGlue K ⊤ f (cokernel.π f) (cokernel.condition f)
    (nativeD5OriginalOldSameUEnd_pointTupleFiniteCochain K U c)
    (nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive K U f c)
    (nativeD5OriginalOldSameUEnd_pointTupleFinitePrimitive_differential K U f c hc)

#print axioms nativeD5OriginalOldSameUEnd_pointTupleFiniteCokernel_read
#print axioms nativeD5OriginalOldSameUEnd_pointTupleFiniteCokernel_glue
end HigherReconstruction.D5ActualAffine
end
