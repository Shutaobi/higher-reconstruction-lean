import D5GeoKMGraphDensePrincipalFromNormalizedCoefficients
import D5GeoKMUniversalOriginalRawWholeVToCommonComparison

/-! Exact dense principal open of every *whole* original raw v frame:
the literal marked P_v U open is Spec of the fixed OldVDenseU ring.
No first or residual coordinate was inverted before taking the graph
kernel quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

local instance wholeOriginalVRawDenseAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def wholeOriginalVRawDenseScalar : FirstUProduct K :=
  MvPolynomial.C (firstVParamProduct K * oldUV K)

def wholeOriginalVBasisDenseDen : OldVChart K := oldVProduct K * oldVCoeff K (MvPolynomial.X none)

private theorem wholeOriginalV_raw_den_read :
    firstVRawToOldV K (wholeOriginalVRawDenseScalar K) = wholeOriginalVBasisDenseDen K := by
  rw [wholeOriginalVRawDenseScalar, firstVRawToOldV_C, map_mul, firstVBase_read_product, firstVBase_read_U]
  rfl

private theorem wholeOriginalV_dense_isLocalization :
    IsLocalization.Away (wholeOriginalVBasisDenseDen K) (OldVDenseU K) := by
  letI : IsLocalization.Away
      (algebraMap (OldVChart K) (OldVDense K) (oldVCoeff K (MvPolynomial.X none))) (OldVDenseU K) := by
    change IsLocalization.Away (gCoeff K (MvPolynomial.X none))
      (Localization.Away (gCoeff K (MvPolynomial.X none)))
    infer_instance
  exact IsLocalization.Away.mul' (OldVDense K) (OldVDenseU K) (oldVProduct K) (oldVCoeff K (MvPolynomial.X none))

private theorem wholeOriginalV_raw_dense_coeff (f : Fin 4 → Bool) :
    (firstOriginalVFrameCommon_read K f).comp (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K) =
      (algebraMap (OldVChart K) (OldVDenseU K)).comp (firstVRawToOldV K) := by
  apply RingHom.ext
  intro a
  change firstOriginalVFrameCommon_read K f (MvPolynomial.C a) = firstOriginalVCommon K a
  exact MvPolynomial.eval₂Hom_C _ _ _

def wholeOriginalVRawDenseOpenEquiv (f : Fin 4 → Bool) :
    ActualGraphCut.CutAway (firstOriginalVFrameCommon_read K f) (MvPolynomial.C (wholeOriginalVRawDenseScalar K)) ≃+* OldVDenseU K := by
  letI := wholeOriginalV_dense_isLocalization K
  exact ActualGraphCut.normalizedDensePrincipalEquiv
    (C := FirstUProduct K) (A := FirstOriginalReciprocalRawFour K) (R := OldVChart K) (S := OldVDenseU K)
    MvPolynomial.C (firstVRawToOldV K) (firstOriginalVFrameCommon_read K f) (wholeOriginalVRawDenseScalar K)
    (wholeOriginalVBasisDenseDen K) (wholeOriginalV_raw_den_read K) (wholeOriginalV_raw_dense_coeff K f)
    (firstVRawToChart_surjective K)

theorem wholeOriginalVRawDenseOpenEquiv_read (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    wholeOriginalVRawDenseOpenEquiv K f
      (algebraMap (ActualGraphCut.Cut (firstOriginalVFrameCommon_read K f))
        (ActualGraphCut.CutAway (firstOriginalVFrameCommon_read K f) (MvPolynomial.C (wholeOriginalVRawDenseScalar K)))
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) = firstOriginalVFrameCommon_read K f a := by
  letI := wholeOriginalV_dense_isLocalization K
  exact ActualGraphCut.normalizedDensePrincipalEquiv_read
    (C := FirstUProduct K) (A := FirstOriginalReciprocalRawFour K) (R := OldVChart K) (S := OldVDenseU K)
    MvPolynomial.C (firstVRawToOldV K) (firstOriginalVFrameCommon_read K f) (wholeOriginalVRawDenseScalar K)
    (wholeOriginalVBasisDenseDen K) (wholeOriginalV_raw_den_read K) (wholeOriginalV_raw_dense_coeff K f)
    (firstVRawToChart_surjective K) a

#print axioms wholeOriginalVRawDenseOpenEquiv
#print axioms wholeOriginalVRawDenseOpenEquiv_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
