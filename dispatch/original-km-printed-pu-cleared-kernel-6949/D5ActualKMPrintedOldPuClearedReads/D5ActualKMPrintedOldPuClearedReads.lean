import D5GeoKMUniversalSixthActualGraphRatios

/-! The cleared published residual pairs on the actual u=1 chart,
in the native reciprocal frame of the last projective factor. All
readings are on full D(Pu), before V is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def originalKMPrintedPuLambda (k : Fin 5) : OldUBase K :=
  1 + oldURoot K k * oldUV K

def originalKMPrintedPuH : OldUBase K :=
  1 + oldUZ K * oldUV K ^ 2

def originalKMPrintedPuTail (j : Fin 4) : OldUBase K :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin 5 => j.castSucc < k),
    originalKMPrintedPuLambda K k

def originalKMPrintedPuNumerator (j : Fin 4) : OldUBase K :=
  if j.val = 3 then oldUV K * originalKMPrintedPuLambda K 4
  else oldUV K ^ (2 - j.val) * originalKMPrintedPuH K

def originalKMPrintedPuDenominator (j : Fin 4) : OldUBase K :=
  if j.val = 3 then originalKMPrintedPuH K
  else originalKMPrintedPuTail K j

theorem originalKMPrintedPu_lambda (k : Fin 5) :
    originalKMPrintedPuLambda K k = oldULambda K k := by
  simp only [originalKMPrintedPuLambda, oldULambda, mul_comm]

theorem originalKMPrintedPu_h : originalKMPrintedPuH K = oldUH K := by
  simp only [originalKMPrintedPuH, oldUH, mul_comm]

theorem originalKMPrintedPu_numerator (j : Fin 4) :
    originalKMPrintedPuNumerator K j = universalSixthGraphNumerator K j := by
  simp only [originalKMPrintedPuNumerator, universalSixthGraphNumerator,
    originalKMPrintedPu_lambda, originalKMPrintedPu_h]

theorem originalKMPrintedPu_denominator (j : Fin 4) :
    originalKMPrintedPuDenominator K j = universalSixthGraphDenominator K j := by
  simp only [originalKMPrintedPuDenominator, universalSixthGraphDenominator, originalKMPrintedPu_h,
    originalKMPrintedPuTail, universalSixthTail, universalSixthTailIndices, originalKMPrintedPu_lambda]

variable [CharZero K]

theorem originalKMPrintedPu_denominator_unit (j : Fin 4) :
    IsUnit (oldUBaseToPu K (originalKMPrintedPuDenominator K j)) := by
  rw [originalKMPrintedPu_denominator]
  exact universalSixthGraphDenominator_isUnit K j

def originalKMPrintedPuRatio (j : Fin 4) : OldUPrincipal K :=
  oldUBaseToPu K (originalKMPrintedPuNumerator K j) *
    ↑((originalKMPrintedPu_denominator_unit K j).unit⁻¹)

theorem originalKMPrintedPu_ratio_mul_denominator (j : Fin 4) :
    originalKMPrintedPuRatio K j * oldUBaseToPu K (originalKMPrintedPuDenominator K j) =
      oldUBaseToPu K (originalKMPrintedPuNumerator K j) := by
  rw [originalKMPrintedPuRatio, mul_assoc,
    Units.inv_mul_of_eq (originalKMPrintedPu_denominator_unit K j).unit_spec, mul_one]

theorem originalKMPrintedPu_ratio_native (j : Fin 4) :
    originalKMPrintedPuRatio K j = universalSixthGraphRatio K j := by
  have h := originalKMPrintedPu_ratio_mul_denominator K j
  rw [originalKMPrintedPu_denominator, originalKMPrintedPu_numerator] at h
  exact (universalSixthGraphDenominator_isUnit K j).mul_right_cancel
    (h.trans (universalSixthGraphRatio_mul_denominator K j).symm)

#print axioms originalKMPrintedPu_numerator
#print axioms originalKMPrintedPu_denominator
#print axioms originalKMPrintedPu_denominator_unit
#print axioms originalKMPrintedPu_ratio_native
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
