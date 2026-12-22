import D5GeoKMUniversalFirstActualOldBNonzero
import D5GeoKMUniversalFirstActualVCutEquiv
import HROriginalKMOriginalResidualOffWireReads

/-! The certified old V witness on its genuine D(P_v) reads old
B=-1. The actual old V equation and the same P_v unit imply its
X′-read is nonzero. No private witness definition, new chart
or arc specialization is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB

open W4Universal HROriginalWireBase HROriginalFirstVWireSide HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

def originalOldGenericVPoint : OldVChart K →+* K :=
  (oldVWitnessOnPv K).comp (oldVOpen K)

theorem originalOldGenericVPoint_B : originalOldGenericVPoint K (originalOldVB K) = -1 :=
  oldVWitness_reads_B K

theorem originalOldGenericVPoint_X_ne_zero [CharZero K] :
    originalOldGenericVPoint K (oldVX K) ≠ 0 := by
  let f := originalOldGenericVPoint K
  have h : oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) = 0 := by
    change oldVMk K (MvPolynomial.X false) * oldVMk K (MvPolynomial.X true) +
      oldVMk K (MvPolynomial.C (2 * vProduct K)) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hr : oldVX K * oldVY K + 2 * oldVProduct K = 0 := by
    simpa only [map_mul, map_ofNat, oldVProduct] using h
  have hu : IsUnit (f (oldVProduct K)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := OldVDense K) (oldVProduct K)).map (oldVWitnessOnPv K)
  intro hx
  change f (oldVX K) = 0 at hx
  have hz := congrArg f hr
  simp only [map_add, map_mul, map_zero, map_ofNat, hx, zero_mul, zero_add] at hz
  exact hu.ne_zero ((mul_eq_zero.mp hz).resolve_left (by norm_num))

theorem originalOldGenericVWire_B :
    residualWireRead K (originalVWireSide K).b = originalOldVB K := by
  change actualFirstVCutEquiv K (vRead K (originalVWireSide K).b) = _
  rw [originalVSurface_read_B]
  exact actualFirstVCutEquiv_B K

def originalOldGenericWirePoint : HROriginalWireBase.Surface K →+* K :=
  (originalOldGenericVPoint K).comp (residualWireRead K)

theorem originalOldGenericWirePoint_B :
    originalOldGenericWirePoint K (originalVWireSide K).b = -1 := by
  change originalOldGenericVPoint K (residualWireRead K (originalVWireSide K).b) = _
  rw [originalOldGenericVWire_B, originalOldGenericVPoint_B]

theorem originalOldWireB_not_zero : (originalVWireSide K).b ≠ 0 := by
  intro h
  have hr := originalOldGenericWirePoint_B K
  rw [h, map_zero] at hr
  exact (by norm_num : (0 : K) ≠ -1) hr

#print axioms originalOldGenericVPoint_X_ne_zero
#print axioms originalOldGenericVWire_B
#print axioms originalOldWireB_not_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
