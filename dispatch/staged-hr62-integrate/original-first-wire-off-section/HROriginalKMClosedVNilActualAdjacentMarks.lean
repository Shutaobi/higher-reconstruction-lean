import HROriginalKMClosedVActualAdjacentCoordinates
import HROriginalKMActualClosedVNilAnnihilator
import HROriginalKMClosedVNilAxisMultiply

/-! The three coefficient cuts on the *same* nonreduced two common
charts, proved using their actual v and q reads. Generalized
quotients by ann(e) are not used as chart rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface HROriginalKMOriginalFieldFibrePairs
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilActualFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

local instance closedVNilActualPairRing (j : Fin 4) : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ))
    i hi (residue c)

def closedVAdjNilFst (j : Fin 4) : OriginalClosedAdjacentPairRing K c i hi j :=
  closedVAdjFst K c i hi j (originalClosedVNilGenerator K c i hi j.castSucc)

def closedVAdjNilSnd (j : Fin 4) : OriginalClosedAdjacentPairRing K c i hi j :=
  closedVAdjSnd K c i hi j (originalClosedVNilGenerator K c i hi j.succ)

private theorem closedVAdjNilFst_old (j : Fin 4) :
    closedVAdjNilFst K c i hi j =
      originalClosedAdjacentPairLeft K c i hi j (originalClosedVNilOld K j.castSucc) :=
  originalClosedAdjacentPairLeft_reads K c i hi j _

private theorem closedVAdjNilSnd_old (j : Fin 4) :
    closedVAdjNilSnd K c i hi j =
      originalClosedAdjacentPairRight K c i hi j (originalClosedVNilOld K j.succ) :=
  originalClosedAdjacentPairRight_reads K c i hi j _

theorem closedVAdjNil_first :
    closedVAdjNilFst K c i hi 1 = closedVAdjNilSnd K c i hi 1 := by
  rw [closedVAdjNilFst_old, closedVAdjNilSnd_old]
  exact originalClosedVNilGenerator_firstGlue K c i hi

theorem closedVAdjNil_second :
    closedVAdjNilSnd K c i hi 2 * closedVAdjPolyFst K c i hi 2 (closedVq K) =
      closedVAdjNilFst K c i hi 2 := by
  rw [closedVAdjNilSnd_old, closedVAdjNilFst_old]
  unfold closedVq
  rw [closedVAdjPolyFst_X]
  exact originalClosedVNilGenerator_secondGlue K c i hi

private theorem closedVNil_actual_p_one :
    originalClosedVNilGenerator K c i hi 1 * closedVActualPolynomialRead K c i hi 1 (closedVp K) = 0 := by
  exact (originalClosedV_nil_ann_iff K c i hi 1 (closedVp K)).mpr (dvd_refl _)

private theorem closedVNil_actual_pq_two :
    originalClosedVNilGenerator K c i hi 2 * closedVActualPolynomialRead K c i hi 2 (closedVv K) = 0 := by
  exact (originalClosedV_nil_ann_iff K c i hi 2 (closedVv K)).mpr (closedVNilAnn_dvd_v K 2)

theorem closedVAdjNilFst_one_kills_p :
    closedVAdjNilFst K c i hi 1 * closedVAdjPolyFst K c i hi 1 (closedVp K) = 0 := by
  let f := closedVAdjFst K c i hi 1
  have h := congrArg f (closedVNil_actual_p_one K c i hi)
  rw [f.map_mul, f.map_zero] at h
  exact h

private theorem cancel_second_of_nil_mul {B : Type u} [CommRing B] (n p q : B)
    (hu : IsUnit q) (h : n * (p*q)=0) : n*p=0 :=
  hu.mul_left_inj.mp (((mul_assoc n p q).trans h).trans (zero_mul q).symm)

theorem closedVAdjNilFst_two_kills_p :
    closedVAdjNilFst K c i hi 2 * closedVAdjPolyFst K c i hi 2 (closedVp K) = 0 := by
  let f := closedVAdjFst K c i hi 2
  let n := closedVAdjNilFst K c i hi 2
  let P := closedVAdjPolyFst K c i hi 2
  have h := congrArg f (closedVNil_actual_pq_two K c i hi)
  rw [f.map_mul, f.map_zero] at h
  change n * P (closedVv K) = 0 at h
  rw [closedVv, P.map_mul] at h
  exact cancel_second_of_nil_mul n (P (closedVp K)) (P (closedVq K))
    (isUnit_of_mul_eq_one _ _ (closedVAdjPoly_inverse K c i hi 2)) h

theorem closedVAdjNilSnd_one_kills_q :
    closedVAdjNilSnd K c i hi 1 * closedVAdjPolySnd K c i hi 1 (closedVq K) = 0 := by
  let f := closedVAdjSnd K c i hi 1
  let n := closedVAdjNilSnd K c i hi 1
  let P := closedVAdjPolySnd K c i hi 1
  have h := congrArg f (closedVNil_actual_pq_two K c i hi)
  rw [f.map_mul, f.map_zero] at h
  change n * P (closedVv K) = 0 at h
  rw [closedVv, P.map_mul, mul_comm (P (closedVp K))] at h
  exact cancel_second_of_nil_mul n (P (closedVq K)) (P (closedVp K))
    (isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (closedVAdjPoly_inverse K c i hi 1))) h

#print axioms closedVAdjNil_first
#print axioms closedVAdjNil_second
#print axioms closedVAdjNilFst_one_kills_p
#print axioms closedVAdjNilFst_two_kills_p
#print axioms closedVAdjNilSnd_one_kills_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
