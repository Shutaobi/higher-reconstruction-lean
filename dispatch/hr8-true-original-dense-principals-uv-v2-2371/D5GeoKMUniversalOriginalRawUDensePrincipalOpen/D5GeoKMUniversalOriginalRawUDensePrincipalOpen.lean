import D5GeoKMGraphDensePrincipalFromNormalizedCoefficients
import D5GeoKMUniversalOriginalRawWholeUToCommonComparison
import HROriginalKMAwayPresentation

/-! Exact dense principal open of every *whole* original raw u frame.
Take the graph kernel before localization, then invert the literal
P_u V product; the resulting ring is the same OldVDenseU (via the
verified original reciprocal comparison), on every ambient element. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance wholeOriginalURawDenseAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def wholeOriginalURawDenseScalar : FirstUProduct K :=
  MvPolynomial.C (oldUPu K * oldUV K)

def wholeOriginalUBasisDenseDen : OldUChart K := oldUCoeff K (oldUPu K) * oldUCoeff K (oldUV K)

omit [CharZero K] in
private theorem wholeOriginalU_raw_den_read :
    firstURawToChart K (wholeOriginalURawDenseScalar K) = wholeOriginalUBasisDenseDen K := by
  rw [wholeOriginalURawDenseScalar, firstURawToChart_C, map_mul]
  rfl

omit [CharZero K] in
private theorem wholeOriginalU_dense_isLocalization :
    IsLocalization.Away (wholeOriginalUBasisDenseDen K) (OldUPrincipalV K) := by
  letI : IsLocalization.Away
      (algebraMap (OldUChart K) (OldUPrincipal K) (oldUCoeff K (oldUV K))) (OldUPrincipalV K) := by
    change IsLocalization.Away (oldUBaseToPu K (oldUV K))
      (Localization.Away (oldUBaseToPu K (oldUV K)))
    infer_instance
  exact IsLocalization.Away.mul' (OldUPrincipal K) (OldUPrincipalV K)
    (oldUCoeff K (oldUPu K)) (oldUCoeff K (oldUV K))

private def wholeOriginalU_alt_dense (f : Fin 4 → Bool) : FirstOriginalReciprocalRawFour K →+* OldUPrincipalV K :=
  (exactOldVDenseUToSixthV K).comp (firstOriginalUFrameCommon_read K f)

private theorem wholeOriginalU_raw_dense_coeff (f : Fin 4 → Bool) :
    (wholeOriginalU_alt_dense K f).comp (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K) =
      (algebraMap (OldUChart K) (OldUPrincipalV K)).comp (firstURawToChart K) := by
  apply RingHom.ext
  intro a
  change exactOldVDenseUToSixthV K (firstOriginalUFrameCommon_read K f (MvPolynomial.C a)) =
    universalSixthChartRead K (firstURawToChart K a)
  have h : firstOriginalUFrameCommon_read K f (MvPolynomial.C a) = firstOriginalUCommon K a :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [h]
  exact DFunLike.congr_fun (exactReciprocal_sixth_roundtrip K) (universalSixthChartRead K (firstURawToChart K a))

private def wholeOriginalU_alt_dense_open_equiv (f : Fin 4 → Bool) :
    ActualGraphCut.CutAway (wholeOriginalU_alt_dense K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)) ≃+* OldUPrincipalV K := by
  letI := wholeOriginalU_dense_isLocalization K
  exact ActualGraphCut.normalizedDensePrincipalEquiv
    (C := FirstUProduct K) (A := FirstOriginalReciprocalRawFour K) (R := OldUChart K) (S := OldUPrincipalV K)
    MvPolynomial.C (firstURawToChart K) (wholeOriginalU_alt_dense K f) (wholeOriginalURawDenseScalar K)
    (wholeOriginalUBasisDenseDen K) (wholeOriginalU_raw_den_read K) (wholeOriginalU_raw_dense_coeff K f)
    (firstURawToChart_surjective K)

private theorem wholeOriginalU_alt_dense_open_equiv_read (f : Fin 4 → Bool)
    (a : FirstOriginalReciprocalRawFour K) :
    wholeOriginalU_alt_dense_open_equiv K f
      (algebraMap (ActualGraphCut.Cut (wholeOriginalU_alt_dense K f))
        (ActualGraphCut.CutAway (wholeOriginalU_alt_dense K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)))
        (ActualGraphCut.cutRead (wholeOriginalU_alt_dense K f) a)) = wholeOriginalU_alt_dense K f a := by
  letI := wholeOriginalU_dense_isLocalization K
  exact ActualGraphCut.normalizedDensePrincipalEquiv_read
    (C := FirstUProduct K) (A := FirstOriginalReciprocalRawFour K) (R := OldUChart K) (S := OldUPrincipalV K)
    MvPolynomial.C (firstURawToChart K) (wholeOriginalU_alt_dense K f) (wholeOriginalURawDenseScalar K)
    (wholeOriginalUBasisDenseDen K) (wholeOriginalU_raw_den_read K) (wholeOriginalU_raw_dense_coeff K f)
    (firstURawToChart_surjective K) a

private theorem wholeOriginalU_alt_ker (f : Fin 4 → Bool) :
    RingHom.ker (firstOriginalUFrameCommon_read K f) = RingHom.ker (wholeOriginalU_alt_dense K f) := by
  rw [wholeOriginalU_alt_dense, RingHom.ker_comp_of_injective _ (exactReciprocalSixthCommonEquiv K).symm.injective]

private def wholeOriginalU_cut_to_alt (f : Fin 4 → Bool) :
    ActualGraphCut.Cut (firstOriginalUFrameCommon_read K f) ≃+* ActualGraphCut.Cut (wholeOriginalU_alt_dense K f) :=
  Ideal.quotEquivOfEq (wholeOriginalU_alt_ker K f)

private theorem wholeOriginalU_cut_to_alt_mk (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    wholeOriginalU_cut_to_alt K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) a) =
      ActualGraphCut.cutRead (wholeOriginalU_alt_dense K f) a :=
  Ideal.quotEquivOfEq_mk _ _

private abbrev wholeOriginalU_oldMark (f : Fin 4 → Bool) :=
  ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K))

private abbrev wholeOriginalU_altMark (f : Fin 4 → Bool) :=
  ActualGraphCut.cutRead (wholeOriginalU_alt_dense K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K))

private def wholeOriginalU_dense_cut_to_alt (f : Fin 4 → Bool) :
    ActualGraphCut.CutAway (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)) ≃+*
      ActualGraphCut.CutAway (wholeOriginalU_alt_dense K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)) :=
  HROriginalKMAwayPresentation.transportAway (wholeOriginalU_cut_to_alt K f)
    (wholeOriginalU_oldMark K f) (wholeOriginalU_altMark K f)
    (wholeOriginalU_cut_to_alt_mk K f (MvPolynomial.C (wholeOriginalURawDenseScalar K)))

private theorem wholeOriginalU_dense_cut_to_alt_read (f : Fin 4 → Bool)
    (a : FirstOriginalReciprocalRawFour K) :
    wholeOriginalU_dense_cut_to_alt K f
      (algebraMap (ActualGraphCut.Cut (firstOriginalUFrameCommon_read K f))
        (ActualGraphCut.CutAway (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) a)) =
      algebraMap (ActualGraphCut.Cut (wholeOriginalU_alt_dense K f))
        (ActualGraphCut.CutAway (wholeOriginalU_alt_dense K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)))
        (ActualGraphCut.cutRead (wholeOriginalU_alt_dense K f) a) := by
  have h := HROriginalKMAwayPresentation.transportAway_read (wholeOriginalU_cut_to_alt K f)
    (wholeOriginalU_oldMark K f) (wholeOriginalU_altMark K f)
    (wholeOriginalU_cut_to_alt_mk K f (MvPolynomial.C (wholeOriginalURawDenseScalar K)))
    (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) a)
  exact h.trans (congrArg (algebraMap (ActualGraphCut.Cut (wholeOriginalU_alt_dense K f))
    (ActualGraphCut.CutAway (wholeOriginalU_alt_dense K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K))))
    (wholeOriginalU_cut_to_alt_mk K f a))

def wholeOriginalURawDenseOpenEquiv (f : Fin 4 → Bool) :
    ActualGraphCut.CutAway (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)) ≃+* OldVDenseU K :=
  ((wholeOriginalU_dense_cut_to_alt K f).trans (wholeOriginalU_alt_dense_open_equiv K f)).trans
    (exactReciprocalSixthCommonEquiv K)

theorem wholeOriginalURawDenseOpenEquiv_read (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    wholeOriginalURawDenseOpenEquiv K f
      (algebraMap (ActualGraphCut.Cut (firstOriginalUFrameCommon_read K f))
        (ActualGraphCut.CutAway (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (wholeOriginalURawDenseScalar K)))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) a)) = firstOriginalUFrameCommon_read K f a := by
  rw [wholeOriginalURawDenseOpenEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    wholeOriginalU_dense_cut_to_alt_read, wholeOriginalU_alt_dense_open_equiv_read]
  exact DFunLike.congr_fun (exactReciprocal_oldV_roundtrip K) (firstOriginalUFrameCommon_read K f a)

#print axioms wholeOriginalURawDenseOpenEquiv
#print axioms wholeOriginalURawDenseOpenEquiv_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
