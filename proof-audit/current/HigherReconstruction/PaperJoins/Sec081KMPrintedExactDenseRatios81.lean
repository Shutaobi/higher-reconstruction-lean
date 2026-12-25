import D5GeoKMUniversalSixthActualGraphRatios
import D5GeoKMUniversalFirstActualVCutForward
import D5GeoKMUniversalOriginalVFrameCutCover
import D5GeoKMUniversalSixthActualOriginalPairScaling
import D5GeoKMUniversalOldUReciprocalSixthCover

/-! With the first Katz–Morrison blowup coordinates [u:v], the D5 residual
pairs printed in KM92 p.22 are exactly the following homogeneous expressions:
  [v^(3−k)(v²Z+u²):∏_{q=k+1}^5(u+b_q v)] for k=1,2,3;
  [v²Z+u²:v(u+b_5 v)] for k=4.
This module proves the literal readings in the actual v=1 and u=1 native
charts, including the last reciprocal frame and simultaneous scaling of
BOTH projective coordinates on the actual overlap. No named-scheme
isomorphism is postulated. -/
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000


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
  simp only [originalKMPrintedPuLambda, oldULambda]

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




/-! Katz–Morrison §4, p.22, on the literal old v=1 chart. The
numerator is the actual Z+U² read from the original polynomial
variables. Each denominator is the ordered printed tail before
any arc or completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

abbrev originalKMPrintedVBaseDense : OldUBase K →+* OldVDense K :=
  (oldVOpen K).comp (firstVBaseToOldV K)

def originalKMPrintedVTail (j : Fin 4) : OldUBase K :=
  ∏ k ∈ universalSixthTailIndices j, (oldUV K + oldURoot K k)

theorem originalKMPrintedV_gY :
    originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2) = gY K :=
  congrArg (oldVOpen K) (firstVBase_read_Y K)

theorem originalKMPrintedV_suffix (j : Fin 4) :
    originalKMPrintedVBaseDense K (originalKMPrintedVTail K j) =
      gCoeff K (suffixAt K j.castSucc) := by
  have tail : suffixAt K j.castSucc = ∏ k ∈ universalSixthTailIndices j, ell K k := by
    rw [universalSixthTailIndices, Finset.prod_filter, Fin.prod_univ_five]
    rfl
  rw [tail]
  simp only [originalKMPrintedVTail, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  change oldVOpen K (firstVBaseToOldV K (oldUV K + oldURoot K k)) =
    oldVOpen K (oldVCoeff K (ell K k))
  apply congrArg (oldVOpen K)
  simp only [map_add, firstVBase_read_U, firstVBase_read_root, ell, originalOldVU]

theorem originalKMPrintedV_frame_ratio (frame : Fin 4 → Bool) (j : Fin 4) :
    actualOriginalVFrameRead K frame (MvPolynomial.X j) =
      if frame j = true then originalKMPrintedVBaseDense K (originalKMPrintedVTail K j) * gInvY K
      else originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2) * oldInvSuffix K j.castSucc := by
  change MvPolynomial.eval₂Hom (oldVOpen K) (actualOriginalVFrameVar K frame) (MvPolynomial.X j) = _
  rw [MvPolynomial.eval₂Hom_X', actualOriginalVFrameVar, originalKMPrintedV_gY, originalKMPrintedV_suffix]

#print axioms originalKMPrintedV_gY
#print axioms originalKMPrintedV_suffix
#print axioms originalKMPrintedV_frame_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end




/-! Both coordinates of the printed old v=1 residual pair, not
merely its quotient, agree with the u=1 continuation by the same
unit. The cleared pairs are defined on the literal D(P_u) before
inverting V; the comparison is on its actual common open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def originalKMPrintedVPairRead (j : Fin 4) : OldVDense K × OldVDense K :=
  if j.val = 3 then
    (originalKMPrintedVBaseDense K (originalKMPrintedVTail K j),
      originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2))
  else
    (originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2),
      originalKMPrintedVBaseDense K (originalKMPrintedVTail K j))

theorem originalKMPrintedVPairRead_native (j : Fin 4) :
    originalKMPrintedVPairRead K j =
      (actualSixthOldPairNumerator K j, actualSixthOldPairDenominator K j) := by
  by_cases h : j.val = 3
  · simp only [originalKMPrintedVPairRead, if_pos h, originalKMPrintedV_gY,
      originalKMPrintedV_suffix, actualSixthOldPairNumerator, actualSixthOldPairDenominator,
      actualSixthOldPairTail]
  · simp only [originalKMPrintedVPairRead, if_neg h, originalKMPrintedV_gY,
      originalKMPrintedV_suffix, actualSixthOldPairNumerator, actualSixthOldPairDenominator,
      actualSixthOldPairTail]

theorem originalKMPrintedVPairRead_continues_on_sixth (j : Fin 4) :
    (universalOldVDenseToSixth K (originalKMPrintedVPairRead K j).1,
      universalOldVDenseToSixth K (originalKMPrintedVPairRead K j).2) =
    (actualSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphNumerator K j),
      actualSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphDenominator K j)) := by
  rw [originalKMPrintedVPairRead_native]
  exact Prod.ext (actualSixthOldPairNumerator_scaled K j) (actualSixthOldPairDenominator_scaled K j)

#print axioms originalKMPrintedVPairRead_native
#print axioms originalKMPrintedVPairRead_continues_on_sixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
