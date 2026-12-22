import D5ActualOriginalKMFullAffineMomentBaseAlgEquiv
import D5GeoActualCartanDeformationPolynomial
import D5GeoActualCartanDeformationWeights

/-! The literal surface coefficient arrow on the exact affine CBH
trace quotient. All six labelled moment values read back on that
same quotient. This does not present the extending corner. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl

universe u
variable (K : Type u) [Field K] [CharZero K]

def originalCBHTraceCartanRead : Vec (ActualCBHAffineTraceBase K) :=
  fun j => (originalKMFullAffineMomentBaseAlgEquiv K).symm (actualCartanUniversalRoot K j)

theorem originalCBHTraceCartanRead_toKM (j : Index) :
    originalKMFullAffineMomentBaseAlgEquiv K (originalCBHTraceCartanRead K j) =
      actualCartanUniversalRoot K j :=
  (originalKMFullAffineMomentBaseAlgEquiv K).apply_symm_apply _

theorem originalCBHTraceCartanRead_moments (v : Option (Fin 5)) :
    actualD5AffineMoment (originalCBHTraceCartanRead K) v =
      actualCBHTraceClass K (MvPolynomial.X v) := by
  let e := originalKMFullAffineMomentBaseAlgEquiv K
  let f : ActualCBHAffineTraceBase K →+* OriginalParameters K := e.toRingEquiv.toRingHom
  apply e.injective
  have hf : (f ∘ originalCBHTraceCartanRead K) = actualCartanUniversalRoot K :=
    funext (originalCBHTraceCartanRead_toKM K)
  calc
    f (actualD5AffineMoment (originalCBHTraceCartanRead K) v) =
        actualD5AffineMoment (f ∘ originalCBHTraceCartanRead K) v :=
      actualD5AffineMoment_map f _ v
    _ = originalKMExtendedMoment K v :=
      congrArg (fun b : Vec (OriginalParameters K) => actualD5AffineMoment b v) hf
    _ = _ := (originalKMFullAffineMomentBaseAlgEquiv_reads K v).symm

def originalCBHTraceCoefficientRead :
    D5DeformationCoefficientRing K →+* ActualCBHAffineTraceBase K :=
  (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom.comp
    (actualD5DeformationBaseRead K)

theorem originalCBHTraceCoefficientRead_C (a : K) :
    originalCBHTraceCoefficientRead K (MvPolynomial.C a) =
      algebraMap K (ActualCBHAffineTraceBase K) a := by
  change (originalKMFullAffineMomentBaseAlgEquiv K).symm (actualD5DeformationBaseRead K (MvPolynomial.C a)) = _
  rw [actualD5DeformationBaseRead, MvPolynomial.eval₂Hom_C]
  exact (originalKMFullAffineMomentBaseAlgEquiv K).symm.commutes a

theorem originalCBHTraceCoefficientRead_X (j : Fin 5) :
    originalCBHTraceCoefficientRead K (MvPolynomial.X j) =
      actualD5DeformationCoordinates (originalCBHTraceCartanRead K) j := by
  change (originalKMFullAffineMomentBaseAlgEquiv K).symm
    (actualD5DeformationBaseRead K (MvPolynomial.X j)) = _
  rw [actualD5DeformationBaseRead, MvPolynomial.eval₂Hom_X']
  exact (actualD5DeformationCoordinates_map
    (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom
      (actualCartanUniversalRoot K) j).symm

theorem originalCBHTraceCoefficientRead_toKM (a : D5DeformationCoefficientRing K) :
    originalKMFullAffineMomentBaseAlgEquiv K (originalCBHTraceCoefficientRead K a) =
      actualD5DeformationBaseRead K a :=
  (originalKMFullAffineMomentBaseAlgEquiv K).apply_symm_apply _

#print axioms originalCBHTraceCartanRead_toKM
#print axioms originalCBHTraceCartanRead_moments
#print axioms originalCBHTraceCoefficientRead_C
#print axioms originalCBHTraceCoefficientRead_X
#print axioms originalCBHTraceCoefficientRead_toKM
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
