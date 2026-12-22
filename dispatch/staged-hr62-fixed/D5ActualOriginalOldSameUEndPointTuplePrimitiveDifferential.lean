import D5ActualOriginalOldSameUEndPointTupleClosedPair
import D5ActualOriginalCechPointProductDifferential

/-! The literal degree-zero primitive in the same point-product
target. The input is a closed cochain of the same old U; both
target slots are the actual original Fin 6 tuple intersections.
This neither builds the injective resolution nor identifies RΓ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : nativeD5OriginalOldSameUPointEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

theorem nativeD5OriginalOldSameUEnd_pointTuplePrimitive_differential
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    nativeD5OriginalCechPointProductDifferential K I 0
        (nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c) =
      nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c := by
  let b := nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c
  let d := nativeD5OriginalCechPointProductDifferential K I 0 b
  let z := nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c
  change d = z
  funext t x
  change nativeD5OriginalCechPointProductRead K I d t x.property =
    nativeD5OriginalCechPointProductRead K I z t x.property
  have h := nativeD5OriginalCechPointProductDifferential_read K I 0 b t x.property
  have hp := nativeD5OriginalOldSameUEnd_pointTuplePrimitive_closedPair K U f c hc t x.property
  rw [Fin.sum_univ_two] at h
  norm_num [sub_eq_add_neg] at h hp
  exact h.trans hp

#print axioms nativeD5OriginalOldSameUEnd_pointTuplePrimitive_differential
end HigherReconstruction.D5ActualAffine
end
