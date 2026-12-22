import HigherReconstruction.HR67GZOriginalNativeVertexScalarSection

/-! The actual split vertex scalars act on the first-letter layer by its
two literal endpoint labels. The scalar section itself has no first-letter
part. This does not choose a comparison model or a pairing. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg PCTensor Literal
open scoped Classical
universe u
variable {k I J : Type u} [Field k] [Fintype I] (q : GradedQuiver I J)

theorem originalNativeVertexScalarSection_lengthOne_zero (s : I → k) (a : J) :
    originalNativeLengthOneProjection q (chart.values (originalNativeVertexScalarSection q s)) a = 0 := by
  change chart.values (originalNativeVertexScalarSection q s) (originalLengthOneWord q a).val = 0
  rw [originalNativeVertexScalarSection_coeff]
  exact if_neg (fun h => List.noConfusion h)

theorem originalNativeVertexScalarSection_lengthOne_left (s : I → k) (x : q.Path → k) (a : J) :
    originalNativeLengthOneProjection q
        (prod (chart.values (originalNativeVertexScalarSection q s)) x) a =
      s (q.src a) * originalNativeLengthOneProjection q x a := by
  rw [originalNativeLengthOneProjection_product, originalNativeVertexScalarSection_augment,
    originalNativeVertexScalarSection_lengthOne_zero, zero_mul, add_zero]

theorem originalNativeVertexScalarSection_lengthOne_right (s : I → k) (x : q.Path → k) (a : J) :
    originalNativeLengthOneProjection q
        (prod x (chart.values (originalNativeVertexScalarSection q s))) a =
      originalNativeLengthOneProjection q x a * s (q.dst a) := by
  rw [originalNativeLengthOneProjection_product, originalNativeVertexScalarSection_augment,
    originalNativeVertexScalarSection_lengthOne_zero, mul_zero, zero_add]

theorem originalNativeVertexScalarSection_lengthOne_sandwich
    (s t : I → k) (x : q.Path → k) (a : J) :
    originalNativeLengthOneProjection q
        (prod (prod (chart.values (originalNativeVertexScalarSection q s)) x)
          (chart.values (originalNativeVertexScalarSection q t))) a =
      s (q.src a) * originalNativeLengthOneProjection q x a * t (q.dst a) := by
  rw [originalNativeVertexScalarSection_lengthOne_right, originalNativeVertexScalarSection_lengthOne_left]

#print axioms originalNativeVertexScalarSection_lengthOne_zero
#print axioms originalNativeVertexScalarSection_lengthOne_left
#print axioms originalNativeVertexScalarSection_lengthOne_right
#print axioms originalNativeVertexScalarSection_lengthOne_sandwich
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
