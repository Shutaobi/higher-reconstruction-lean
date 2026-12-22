import HROriginalKMClosedAdjacentVPair

/-! The genuine nil generators on the three middle charts of the
literal closed fibre, oriented in their two actual adjacent common
rings. The two transition equalities are in the nonreduced rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open W4Universal UniversalResidual HROriginalChartFieldFibre HROriginalKMOriginalFieldFibrePairs
open GenericDoubleRoot Weyl Singular HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

def originalClosedVNilOld (r : Fin 5) : EAt K r :=
  closedVPivotRestore K r (closedVReducedEquation r (closedVp K) (closedVq K))

private theorem closedVPivotRestore_p (r : Fin 5) :
    closedVPivotRestore K r (closedVp K) = pAt K r :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem closedVPivotRestore_q (r : Fin 5) :
    closedVPivotRestore K r (closedVq K) = qAt K r :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem originalClosedVNilOld_one :
    originalClosedVNilOld K 1 = pAt K 1 * qAt K 1 * (1 - pAt K 1 * qAt K 1 ^ 2) := by
  change closedVPivotRestore K 1 (closedVp K * closedVq K * (1-closedVp K * closedVq K ^ 2)) = _
  simp only [map_mul, map_sub, map_one, map_pow, closedVPivotRestore_p, closedVPivotRestore_q]

private theorem originalClosedVNilOld_two :
    originalClosedVNilOld K 2 = pAt K 2 * qAt K 2 * (1 - qAt K 2) := by
  change closedVPivotRestore K 2 (closedVp K * closedVq K * (1-closedVq K)) = _
  simp only [map_mul, map_sub, map_one, closedVPivotRestore_p, closedVPivotRestore_q]

private theorem originalClosedVNilOld_three :
    originalClosedVNilOld K 3 = pAt K 3 * qAt K 3 * (pAt K 3 - 1) := by
  change closedVPivotRestore K 3 (closedVp K * closedVq K * (closedVp K-1)) = _
  simp only [map_mul, map_sub, map_one, closedVPivotRestore_p, closedVPivotRestore_q]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilActualRing (r : Fin 5) :
    CommRing (originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def originalClosedVNilGenerator (r : Fin 5) :
    originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c) :=
  originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
    (originalClosedVNilOld K r)

theorem originalClosedVNilGenerator_read (r : Fin 5) :
    closedVActualFibreEquiv K c i hi r (originalClosedVNilGenerator K c i hi r) =
      closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K)) := by
  rw [originalClosedVNilGenerator, closedVActualFibreEquiv_read]
  exact congrArg (closedVHypersurfaceRead K r)
    (DFunLike.congr_fun (closedVPivotSpecialize_split K r) (closedVReducedEquation r (closedVp K) (closedVq K)))

theorem originalClosedVNilGenerator_square (r : Fin 5) :
    originalClosedVNilGenerator K c i hi r ^ 2 = 0 := by
  let e : originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c) ≃
      ClosedVHypersurface K r := (closedVActualFibreEquiv K c i hi r).toEquiv
  apply e.injective
  change closedVActualFibreEquiv K c i hi r (originalClosedVNilGenerator K c i hi r ^ 2) =
    closedVActualFibreEquiv K c i hi r (0 : originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c))
  rw [(closedVActualFibreEquiv K c i hi r).map_pow, (closedVActualFibreEquiv K c i hi r).map_zero,
    originalClosedVNilGenerator_read]
  exact closedVNilGenerator_sq_zero r _ _

theorem originalClosedVNilGenerator_firstGlue :
    originalClosedAdjacentPairLeft K c i hi 1 (originalClosedVNilOld K 1) =
      originalClosedAdjacentPairRight K c i hi 1 (originalClosedVNilOld K 2) := by
  let A := originalClosedAdjacentPairLeft K c i hi (1 : Fin 4)
  let B := originalClosedAdjacentPairRight K c i hi (1 : Fin 4)
  change A (originalClosedVNilOld K 1) = B (originalClosedVNilOld K 2)
  rw [originalClosedVNilOld_one, originalClosedVNilOld_two]
  simp only [A.map_mul, A.map_sub, A.map_one, A.map_pow, B.map_mul, B.map_sub, B.map_one]
  change A (pAt K 1) * A (qAt K 1) * (1-A (pAt K 1)*A (qAt K 1)^2) =
    B (pAt K 2) * B (qAt K 2) * (1-B (qAt K 2))
  have hq : B (qAt K 2) = A (qAt K 1) * A (eAtCoeff K 1 (MvPolynomial.X none)) :=
    originalClosedAdjacentPair_q_equal K c i hi 1
  have hv : B (pAt K 2) * B (qAt K 2) = A (eAtCoeff K 1 (MvPolynomial.X none)) :=
    (originalClosedAdjacentPair_right_pq K c i hi 1).trans (originalClosedAdjacentPair_v_equal K c i hi 1)
  have hh : A (pAt K 1) * A (qAt K 1) = A (eAtCoeff K 1 (MvPolynomial.X none)) :=
    originalClosedAdjacentPair_left_pq K c i hi 1
  rw [hv, hq, ← hh]
  ring

theorem originalClosedVNilGenerator_secondGlue :
    originalClosedAdjacentPairRight K c i hi 2 (originalClosedVNilOld K 3) *
      originalClosedAdjacentPairLeft K c i hi 2 (qAt K 2) =
      originalClosedAdjacentPairLeft K c i hi 2 (originalClosedVNilOld K 2) := by
  let A := originalClosedAdjacentPairLeft K c i hi (2 : Fin 4)
  let B := originalClosedAdjacentPairRight K c i hi (2 : Fin 4)
  change B (originalClosedVNilOld K 3) * A (qAt K 2) = A (originalClosedVNilOld K 2)
  rw [originalClosedVNilOld_three, originalClosedVNilOld_two]
  simp only [A.map_mul, A.map_sub, A.map_one, B.map_mul, B.map_sub, B.map_one]
  have hv : B (pAt K 3) * B (qAt K 3) = A (pAt K 2) * A (qAt K 2) :=
    ((originalClosedAdjacentPair_right_pq K c i hi 2).trans
      (originalClosedAdjacentPair_v_equal K c i hi 2)).trans (originalClosedAdjacentPair_left_pq K c i hi 2).symm
  have hpq : A (qAt K 2) * B (pAt K 3) = 1 := originalClosedAdjacentPair_inversePQ K c i hi 2
  rw [hv]
  calc
    _ = (A (pAt K 2) * A (qAt K 2)) * (A (qAt K 2) * B (pAt K 3) - A (qAt K 2)) := by ring
    _ = _ := by rw [hpq]

#print axioms originalClosedVNilGenerator_read
#print axioms originalClosedVNilGenerator_square
#print axioms originalClosedVNilGenerator_firstGlue
#print axioms originalClosedVNilGenerator_secondGlue
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
