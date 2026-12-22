import HROriginalKMClosedVNilActualGlue

/-! The actual nil ideal generator is annihilated by the exact
one-axis/node mark in each genuine chart. In particular the old
v=pq kills that ideal on every pivot; this is scheme-theoretic,
not only a statement about its support on points. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

private theorem closedVReduced_ne_zero (r : Fin 5) :
    closedVReducedEquation r (closedVp K) (closedVq K) ≠ 0 := by
  have hp : closedVp K ≠ 0 := MvPolynomial.X_ne_zero _
  have hq : closedVq K ≠ 0 := MvPolynomial.X_ne_zero _
  let ε : ClosedVPivotPoly K →+* K := MvPolynomial.constantCoeff
  have hP : ε (closedVp K) = 0 := MvPolynomial.constantCoeff_X K false
  have hQ : ε (closedVq K) = 0 := MvPolynomial.constantCoeff_X K true
  have h₀ (z : ClosedVPivotPoly K) (h : ε z = 1) : z ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact zero_ne_one h
  fin_cases r
  · change closedVp K * (1 - closedVp K^2 * closedVq K^3) ≠ 0
    apply mul_ne_zero hp
    apply h₀
    rw [map_sub, map_one, map_mul, map_pow, map_pow, hP, hQ]
    norm_num
  · change closedVp K * closedVq K * (1 - closedVp K * closedVq K^2) ≠ 0
    apply mul_ne_zero (mul_ne_zero hp hq)
    apply h₀
    rw [map_sub, map_one, map_mul, hP, zero_mul, sub_zero]
  · change closedVp K * closedVq K * (1 - closedVq K) ≠ 0
    apply mul_ne_zero (mul_ne_zero hp hq)
    apply h₀
    rw [map_sub, map_one, hQ, sub_zero]
  · change closedVp K * closedVq K * (closedVp K - 1) ≠ 0
    apply mul_ne_zero (mul_ne_zero hp hq)
    intro h
    have hh := congrArg ε h
    rw [map_sub, hP, map_one, zero_sub, map_zero] at hh
    exact (neg_ne_zero.mpr one_ne_zero) hh
  · change closedVq K * (1 - closedVp K^2 * closedVq K) ≠ 0
    apply mul_ne_zero hq
    apply h₀
    rw [map_sub, map_one, map_mul, hQ, mul_zero, sub_zero]

theorem closedVNilAnn_dvd_v (r : Fin 5) :
    closedVNilAnn r (closedVp K) (closedVq K) ∣ closedVv K := by
  fin_cases r
  · exact one_dvd _
  · exact dvd_mul_right _ _
  · exact ⟨-1, by change closedVv K = -(closedVv K) * -1; ring⟩
  · exact ⟨-(closedVp K), by change closedVp K * closedVq K = -closedVq K * -closedVp K; ring⟩
  · exact one_dvd _

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)
local notation "T" => originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)

local instance closedVNilAnnActualRing : CommRing T :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def originalClosedVFibre_v : T :=
  originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
    (eAtCoeff K r (MvPolynomial.X none))

theorem originalClosedVFibre_v_read :
    closedVActualFibreEquiv K c i hi r (originalClosedVFibre_v K c i hi r) =
      closedVHypersurfaceRead K r (closedVv K) := by
  rw [originalClosedVFibre_v, closedVActualFibreEquiv_read, closedVPivotSpecialize_v]
  rfl

theorem originalClosedV_nil_ann_iff (y : ClosedVPivotPoly K) :
    originalClosedVNilGenerator K c i hi r *
      originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
        (closedVPivotRestore K r y) = 0 ↔ closedVNilAnn r (closedVp K) (closedVq K) ∣ y := by
  let E := closedVActualFibreEquiv K c i hi r
  have h : closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K)) *
      closedVHypersurfaceRead K r y = 0 ↔ closedVNilAnn r (closedVp K) (closedVq K) ∣ y :=
    closedVReduced_mem_ann_iff r (closedVp K) (closedVq K) y (closedVReduced_ne_zero K r)
  have hx : E (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
      (closedVPivotRestore K r y)) = closedVHypersurfaceRead K r y := by
    rw [closedVActualFibreEquiv_read]
    exact congrArg (closedVHypersurfaceRead K r) (DFunLike.congr_fun (closedVPivotSpecialize_split K r) y)
  have hy : E (originalClosedVNilGenerator K c i hi r *
      originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
        (closedVPivotRestore K r y)) =
      closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K)) *
        closedVHypersurfaceRead K r y := by
    rw [E.map_mul, hx]
    exact congrArg (fun z => z * closedVHypersurfaceRead K r y) (originalClosedVNilGenerator_read K c i hi r)
  constructor
  · intro hz
    apply h.mp
    rw [← hy, hz, E.map_zero]
  · intro hz
    apply E.injective
    rw [hy, E.map_zero]
    exact h.mpr hz

theorem originalClosedV_nil_times_v :
    originalClosedVNilGenerator K c i hi r * originalClosedVFibre_v K c i hi r = 0 := by
  let E := closedVActualFibreEquiv K c i hi r
  have hv : E (originalClosedVFibre_v K c i hi r) = closedVHypersurfaceRead K r (closedVv K) :=
    originalClosedVFibre_v_read K c i hi r
  have hn : E (originalClosedVNilGenerator K c i hi r) =
      closedVHypersurfaceRead K r (closedVReducedEquation r (closedVp K) (closedVq K)) :=
    originalClosedVNilGenerator_read K c i hi r
  have h : E (originalClosedVNilGenerator K c i hi r * originalClosedVFibre_v K c i hi r) = E (0 : T) := by
    rw [E.map_mul, E.map_zero, hn, hv]
    exact (closedVReduced_mem_ann_iff r (closedVp K) (closedVq K) (closedVv K) (closedVReduced_ne_zero K r)).mpr
      (closedVNilAnn_dvd_v K r)
  exact E.injective h

#print axioms closedVNilAnn_dvd_v
#print axioms originalClosedVFibre_v_read
#print axioms originalClosedV_nil_ann_iff
#print axioms originalClosedV_nil_times_v
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
