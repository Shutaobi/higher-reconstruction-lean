import HROriginalKMOriginalFieldFibrePairs
import HROriginalKMOriginalAdjacentVPair
import HROriginalKMClosedVActualFibre
import HROriginalKMClosedVNilArithmetic

/-! The actual closed adjacent overlap rings inherit the original
reciprocal p/q change. Every occurrence of the next root is killed by
the true closed-point ideal, not by fitting a model of the reduced curve. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open W4Universal UniversalResidual HROriginalKMOriginalAdjacentVPair
open HROriginalKMOriginalFieldFibrePairs HROriginalChartFieldFibre HROriginalKMSixArcPairPrincipal
open GenericDoubleRoot Weyl Singular HROriginalSecondChartOriginalSurface
open HROriginalKMClosedWireOrigin HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev OriginalClosedAdjacentPairRing (j : Fin 4) :=
  originalSixFieldPair K c i hi (residue c) (some j.castSucc) (some j.succ)

def originalClosedAdjacentPairOldRead (j : Fin 4) :
    OriginalAdjacentVPair K j →+* OriginalClosedAdjacentPairRing K c i hi j :=
  originalChartFieldFibre_oldWireRead c
    (originalSixSurfacePair K (some j.castSucc) (some j.succ)) i hi (residue c)

def originalClosedAdjacentPairLeft (j : Fin 4) : EAt K j.castSucc →+* OriginalClosedAdjacentPairRing K c i hi j :=
  (originalClosedAdjacentPairOldRead K c i hi j).comp (originalAdjacentVPairLeft K j)

def originalClosedAdjacentPairRight (j : Fin 4) : EAt K j.succ →+* OriginalClosedAdjacentPairRing K c i hi j :=
  (originalClosedAdjacentPairOldRead K c i hi j).comp (originalAdjacentVPairRight K j)

theorem originalClosedAdjacentPairLeft_reads (j : Fin 4) (x : EAt K j.castSucc) :
    originalSixFieldPairFst K c i hi (residue c) (some j.castSucc) (some j.succ)
      (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K j.castSucc) i hi (residue c) x) =
    originalClosedAdjacentPairLeft K c i hi j x :=
  originalChartFieldFibreMap_old c _ _ _ rfl i hi (residue c) x

theorem originalClosedAdjacentPairRight_reads (j : Fin 4) (x : EAt K j.succ) :
    originalSixFieldPairSnd K c i hi (residue c) (some j.castSucc) (some j.succ)
      (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K j.succ) i hi (residue c) x) =
    originalClosedAdjacentPairRight K c i hi j x :=
  originalChartFieldFibreMap_old c _ _ _
    (originalSixSurfacePair_snd K (some j.castSucc) (some j.succ)) i hi (residue c) x

private theorem originalClosedFibreV_root (r k : Fin 5) :
    originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
      (eAtCoeff K r (MvPolynomial.X (some k))) = 0 := by
  change originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
    (closedVb K r k) = 0
  apply RingHom.mem_ker.mp
  rw [originalClosedChartFibre_old_ker]
  exact closedVRootIdeal_le_original K r (Ideal.subset_span (Set.mem_range_self k))

private theorem originalClosedAdjacentLeft_root (j : Fin 4) (k : Fin 5) :
    originalClosedAdjacentPairLeft K c i hi j (eAtCoeff K j.castSucc (MvPolynomial.X (some k))) = 0 := by
  rw [← originalClosedAdjacentPairLeft_reads K c i hi j (eAtCoeff K j.castSucc (MvPolynomial.X (some k))),
    originalClosedFibreV_root K c i hi j.castSucc k, map_zero]

private theorem originalClosedAdjacentRight_root (j : Fin 4) (k : Fin 5) :
    originalClosedAdjacentPairRight K c i hi j (eAtCoeff K j.succ (MvPolynomial.X (some k))) = 0 := by
  rw [← originalClosedAdjacentPairRight_reads K c i hi j (eAtCoeff K j.succ (MvPolynomial.X (some k))),
    originalClosedFibreV_root K c i hi j.succ k, map_zero]

theorem originalClosedAdjacentPair_inversePQ (j : Fin 4) :
    originalClosedAdjacentPairLeft K c i hi j (qAt K j.castSucc) *
      originalClosedAdjacentPairRight K c i hi j (pAt K j.succ) = 1 := by
  have h := congrArg (originalClosedAdjacentPairOldRead K c i hi j) (originalAdjacentVPair_inversePQ K j)
  rw [map_mul, map_one] at h
  exact h

theorem originalClosedAdjacentPair_q_equal (j : Fin 4) :
    originalClosedAdjacentPairRight K c i hi j (qAt K j.succ) =
      originalClosedAdjacentPairLeft K c i hi j (qAt K j.castSucc) *
        originalClosedAdjacentPairLeft K c i hi j (eAtCoeff K j.castSucc (MvPolynomial.X none)) := by
  have h := congrArg (originalClosedAdjacentPairOldRead K c i hi j) (originalAdjacentVPair_q_equal K j)
  rw [map_mul] at h
  change originalClosedAdjacentPairRight K c i hi j (qAt K j.succ) =
      originalClosedAdjacentPairLeft K c i hi j (qAt K j.castSucc) *
        originalClosedAdjacentPairLeft K c i hi j (eAtCoeff K j.castSucc (ell K j.succ)) at h
  rw [ell, (eAtCoeff K j.castSucc).map_add, (originalClosedAdjacentPairLeft K c i hi j).map_add,
    originalClosedAdjacentLeft_root K c i hi j j.succ, add_zero] at h
  exact h

theorem originalClosedAdjacentPair_left_pq (j : Fin 4) :
    originalClosedAdjacentPairLeft K c i hi j (pAt K j.castSucc) *
      originalClosedAdjacentPairLeft K c i hi j (qAt K j.castSucc) =
    originalClosedAdjacentPairLeft K c i hi j (eAtCoeff K j.castSucc (MvPolynomial.X none)) := by
  rw [← (originalClosedAdjacentPairLeft K c i hi j).map_mul, universal_residual_pq, ell,
    (eAtCoeff K j.castSucc).map_add, (originalClosedAdjacentPairLeft K c i hi j).map_add,
    originalClosedAdjacentLeft_root K c i hi j j.castSucc, add_zero]

theorem originalClosedAdjacentPair_right_pq (j : Fin 4) :
    originalClosedAdjacentPairRight K c i hi j (pAt K j.succ) *
      originalClosedAdjacentPairRight K c i hi j (qAt K j.succ) =
    originalClosedAdjacentPairRight K c i hi j (eAtCoeff K j.succ (MvPolynomial.X none)) := by
  rw [← (originalClosedAdjacentPairRight K c i hi j).map_mul, universal_residual_pq, ell,
    (eAtCoeff K j.succ).map_add, (originalClosedAdjacentPairRight K c i hi j).map_add,
    originalClosedAdjacentRight_root K c i hi j j.succ, add_zero]

theorem originalClosedAdjacentPair_v_equal (j : Fin 4) :
    originalClosedAdjacentPairRight K c i hi j (eAtCoeff K j.succ (MvPolynomial.X none)) =
    originalClosedAdjacentPairLeft K c i hi j (eAtCoeff K j.castSucc (MvPolynomial.X none)) := by
  rw [← originalClosedAdjacentPair_right_pq, originalClosedAdjacentPair_q_equal, ← mul_assoc,
    mul_comm (originalClosedAdjacentPairRight K c i hi j (pAt K j.succ)),
    originalClosedAdjacentPair_inversePQ, one_mul]

#print axioms originalClosedAdjacentPairLeft_reads
#print axioms originalClosedAdjacentPairRight_reads
#print axioms originalClosedAdjacentPair_inversePQ
#print axioms originalClosedAdjacentPair_q_equal
#print axioms originalClosedAdjacentPair_left_pq
#print axioms originalClosedAdjacentPair_right_pq
#print axioms originalClosedAdjacentPair_v_equal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
