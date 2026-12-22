import D5GeoKMUniversalFirstFullWireFlipRaw

/-! Actual reciprocal maps on the complete first-projective overlap.
The only localizers are the first affine ratios V and U themselves.
Neither map uses the later sixth-chart or residual-pivot localizers. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def fullFirstURatio : FirstUProductCut K :=
  firstUProductCutRead K (firstFullWireRatio K)

abbrev FullFirstUReciprocal := Localization.Away (fullFirstURatio K)

def fullFirstURead : FirstUProductCut K →+* FullFirstUReciprocal K := algebraMap _ _
def fullFirstURawRead : FirstUProduct K →+* FullFirstUReciprocal K :=
  (fullFirstURead K).comp (firstUProductCutRead K)
def fullFirstUInverse : FullFirstUReciprocal K :=
  IsLocalization.Away.invSelf (S := FullFirstUReciprocal K) (fullFirstURatio K)

theorem fullFirstU_mul_inverse :
    fullFirstURawRead K (firstFullWireRatio K) * fullFirstUInverse K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FullFirstUReciprocal K) (fullFirstURatio K)

private theorem fullFirstUInverse_unit : IsUnit (fullFirstUInverse K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (fullFirstU_mul_inverse K))

private theorem fullFirstURead_wireB : fullFirstURawRead K (firstUProdWireB K) = 0 := by
  have hm : firstUProdWireB K ∈ firstUProdWireIdeal K := Ideal.subset_span (by simp)
  have hq : firstUProductCutRead K (firstUProdWireB K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  exact (congrArg (fullFirstURead K) hq).trans (fullFirstURead K).map_zero

private theorem fullFirstURead_wireC : fullFirstURawRead K (firstUProdWireC K) = 0 := by
  have hm : firstUProdWireC K ∈ firstUProdWireIdeal K := Ideal.subset_span (by simp)
  have hq : firstUProductCutRead K (firstUProdWireC K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  exact (congrArg (fullFirstURead K) hq).trans (fullFirstURead K).map_zero

def fullFirstVRatio : FirstVProductCut K :=
  firstVProductCutRead K (firstFullWireRatio K)

abbrev FullFirstVReciprocal := Localization.Away (fullFirstVRatio K)

def fullFirstVRead : FirstVProductCut K →+* FullFirstVReciprocal K := algebraMap _ _
def fullFirstVRawRead : FirstUProduct K →+* FullFirstVReciprocal K :=
  (fullFirstVRead K).comp (firstVProductCutRead K)
def fullFirstVInverse : FullFirstVReciprocal K :=
  IsLocalization.Away.invSelf (S := FullFirstVReciprocal K) (fullFirstVRatio K)

theorem fullFirstV_mul_inverse :
    fullFirstVRawRead K (firstFullWireRatio K) * fullFirstVInverse K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FullFirstVReciprocal K) (fullFirstVRatio K)

private theorem fullFirstVInverse_unit : IsUnit (fullFirstVInverse K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (fullFirstV_mul_inverse K))

private theorem fullFirstVRead_wireA : fullFirstVRawRead K (firstVProdWireA K) = 0 := by
  have hm : firstVProdWireA K ∈ firstVProdWireIdeal K := Ideal.subset_span (by simp)
  have hq : firstVProductCutRead K (firstVProdWireA K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  exact (congrArg (fullFirstVRead K) hq).trans (fullFirstVRead K).map_zero

private theorem fullFirstVRead_wireD : fullFirstVRawRead K (firstVProdWireD K) = 0 := by
  have hm : firstVProdWireD K ∈ firstVProdWireIdeal K := Ideal.subset_span (by simp)
  have hq : firstVProductCutRead K (firstVProdWireD K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  exact (congrArg (fullFirstVRead K) hq).trans (fullFirstVRead K).map_zero

private def fullFirstUBaseToV : FirstUProductCut K →+* FullFirstVReciprocal K :=
  Ideal.Quotient.lift (firstUProdWireIdeal K)
    (firstFullWireFlipRaw K (fullFirstVRawRead K) (fullFirstVInverse K))
    (fun _ h => RingHom.mem_ker.mp
      ((firstFullWireFlip_U_kills K (fullFirstVRawRead K) (fullFirstVInverse K)
        (fullFirstV_mul_inverse K) (fullFirstVRead_wireA K) (fullFirstVRead_wireD K)) h))

private theorem fullFirstUBaseToV_read (x : FirstUProduct K) :
    fullFirstUBaseToV K (firstUProductCutRead K x) =
      firstFullWireFlipRaw K (fullFirstVRawRead K) (fullFirstVInverse K) x :=
  Ideal.Quotient.lift_mk _ _ _

private theorem fullFirstUBaseToV_ratio_unit :
    IsUnit (fullFirstUBaseToV K (fullFirstURatio K)) := by
  change IsUnit (fullFirstUBaseToV K (firstUProductCutRead K (firstFullWireRatio K)))
  rw [fullFirstUBaseToV_read, firstFullWireFlipRaw_ratio]
  exact fullFirstVInverse_unit K

def fullFirstUToV : FullFirstUReciprocal K →+* FullFirstVReciprocal K :=
  IsLocalization.Away.lift (S := FullFirstUReciprocal K) (g := fullFirstUBaseToV K)
    (fullFirstURatio K) (fullFirstUBaseToV_ratio_unit K)

private theorem fullFirstUToV_read (x : FirstUProductCut K) :
    fullFirstUToV K (fullFirstURead K x) = fullFirstUBaseToV K x :=
  IsLocalization.Away.lift_eq (S := FullFirstUReciprocal K) (g := fullFirstUBaseToV K)
    (fullFirstURatio K) (fullFirstUBaseToV_ratio_unit K) x

theorem fullFirstUToV_raw (x : FirstUProduct K) :
    fullFirstUToV K (fullFirstURawRead K x) =
      firstFullWireFlipRaw K (fullFirstVRawRead K) (fullFirstVInverse K) x :=
  (fullFirstUToV_read K (firstUProductCutRead K x)).trans (fullFirstUBaseToV_read K x)

theorem fullFirstUToV_ratio : fullFirstUToV K (fullFirstURawRead K (firstFullWireRatio K)) =
    fullFirstVInverse K :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_ratio K _ _)

theorem fullFirstUToV_inverse :
    fullFirstUToV K (fullFirstUInverse K) = fullFirstVRawRead K (firstFullWireRatio K) := by
  have h :
      fullFirstVInverse K * fullFirstUToV K (fullFirstUInverse K) = 1 := by
    simpa only [map_mul, map_one, fullFirstUToV_ratio] using
      congrArg (fullFirstUToV K) (fullFirstU_mul_inverse K)
  exact (fullFirstVInverse_unit K).mul_left_cancel
    (h.trans ((mul_comm _ _).trans (fullFirstV_mul_inverse K)).symm)

theorem fullFirstUToV_scalar (a : K) :
    fullFirstUToV K (fullFirstURawRead K (MvPolynomial.C (MvPolynomial.C a))) =
      fullFirstVRawRead K (MvPolynomial.C (MvPolynomial.C a)) :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_scalar K _ _ a)

theorem fullFirstUToV_Z :
    fullFirstUToV K (fullFirstURawRead K (MvPolynomial.C (oldUZ K))) =
      fullFirstVRawRead K (MvPolynomial.C (oldUZ K)) :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_Z K _ _)

theorem fullFirstUToV_root (j : Fin 5) :
    fullFirstUToV K (fullFirstURawRead K (MvPolynomial.C (oldURoot K j))) =
      fullFirstVRawRead K (MvPolynomial.C (oldURoot K j)) :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_root K _ _ j)

theorem fullFirstUToV_X (j : Bool) :
    fullFirstUToV K (fullFirstURawRead K (MvPolynomial.X j)) =
      fullFirstVRawRead K (MvPolynomial.X j) :=
  (fullFirstUToV_raw K _).trans (firstFullWireFlipRaw_X K _ _ j)

private def fullFirstVBaseToU : FirstVProductCut K →+* FullFirstUReciprocal K :=
  Ideal.Quotient.lift (firstVProdWireIdeal K)
    (firstFullWireFlipRaw K (fullFirstURawRead K) (fullFirstUInverse K))
    (fun _ h => RingHom.mem_ker.mp
      ((firstFullWireFlip_V_kills K (fullFirstURawRead K) (fullFirstUInverse K)
        (fullFirstU_mul_inverse K) (fullFirstURead_wireB K) (fullFirstURead_wireC K)) h))

private theorem fullFirstVBaseToU_read (x : FirstUProduct K) :
    fullFirstVBaseToU K (firstVProductCutRead K x) =
      firstFullWireFlipRaw K (fullFirstURawRead K) (fullFirstUInverse K) x :=
  Ideal.Quotient.lift_mk _ _ _

private theorem fullFirstVBaseToU_ratio_unit :
    IsUnit (fullFirstVBaseToU K (fullFirstVRatio K)) := by
  change IsUnit (fullFirstVBaseToU K (firstVProductCutRead K (firstFullWireRatio K)))
  rw [fullFirstVBaseToU_read, firstFullWireFlipRaw_ratio]
  exact fullFirstUInverse_unit K

def fullFirstVToU : FullFirstVReciprocal K →+* FullFirstUReciprocal K :=
  IsLocalization.Away.lift (S := FullFirstVReciprocal K) (g := fullFirstVBaseToU K)
    (fullFirstVRatio K) (fullFirstVBaseToU_ratio_unit K)

private theorem fullFirstVToU_read (x : FirstVProductCut K) :
    fullFirstVToU K (fullFirstVRead K x) = fullFirstVBaseToU K x :=
  IsLocalization.Away.lift_eq (S := FullFirstVReciprocal K) (g := fullFirstVBaseToU K)
    (fullFirstVRatio K) (fullFirstVBaseToU_ratio_unit K) x

theorem fullFirstVToU_raw (x : FirstUProduct K) :
    fullFirstVToU K (fullFirstVRawRead K x) =
      firstFullWireFlipRaw K (fullFirstURawRead K) (fullFirstUInverse K) x :=
  (fullFirstVToU_read K (firstVProductCutRead K x)).trans (fullFirstVBaseToU_read K x)

theorem fullFirstVToU_ratio : fullFirstVToU K (fullFirstVRawRead K (firstFullWireRatio K)) =
    fullFirstUInverse K :=
  (fullFirstVToU_raw K _).trans (firstFullWireFlipRaw_ratio K _ _)

theorem fullFirstVToU_inverse :
    fullFirstVToU K (fullFirstVInverse K) = fullFirstURawRead K (firstFullWireRatio K) := by
  have h :
      fullFirstUInverse K * fullFirstVToU K (fullFirstVInverse K) = 1 := by
    simpa only [map_mul, map_one, fullFirstVToU_ratio] using
      congrArg (fullFirstVToU K) (fullFirstV_mul_inverse K)
  exact (fullFirstUInverse_unit K).mul_left_cancel
    (h.trans ((mul_comm _ _).trans (fullFirstU_mul_inverse K)).symm)

theorem fullFirstVToU_scalar (a : K) :
    fullFirstVToU K (fullFirstVRawRead K (MvPolynomial.C (MvPolynomial.C a))) =
      fullFirstURawRead K (MvPolynomial.C (MvPolynomial.C a)) :=
  (fullFirstVToU_raw K _).trans (firstFullWireFlipRaw_scalar K _ _ a)

theorem fullFirstVToU_Z :
    fullFirstVToU K (fullFirstVRawRead K (MvPolynomial.C (oldUZ K))) =
      fullFirstURawRead K (MvPolynomial.C (oldUZ K)) :=
  (fullFirstVToU_raw K _).trans (firstFullWireFlipRaw_Z K _ _)

theorem fullFirstVToU_root (j : Fin 5) :
    fullFirstVToU K (fullFirstVRawRead K (MvPolynomial.C (oldURoot K j))) =
      fullFirstURawRead K (MvPolynomial.C (oldURoot K j)) :=
  (fullFirstVToU_raw K _).trans (firstFullWireFlipRaw_root K _ _ j)

theorem fullFirstVToU_X (j : Bool) :
    fullFirstVToU K (fullFirstVRawRead K (MvPolynomial.X j)) =
      fullFirstURawRead K (MvPolynomial.X j) :=
  (fullFirstVToU_raw K _).trans (firstFullWireFlipRaw_X K _ _ j)

#print axioms fullFirstUToV_raw
#print axioms fullFirstVToU_raw
#print axioms fullFirstUToV_ratio
#print axioms fullFirstVToU_ratio
#print axioms fullFirstUToV_inverse
#print axioms fullFirstVToU_inverse
#print axioms fullFirstUToV_root
#print axioms fullFirstVToU_root
#print axioms fullFirstUToV_X
#print axioms fullFirstVToU_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
