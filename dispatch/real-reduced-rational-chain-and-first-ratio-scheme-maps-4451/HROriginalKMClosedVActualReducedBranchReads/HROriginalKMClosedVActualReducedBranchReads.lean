import HROriginalKMClosedVActualReduction
import HROriginalKMClosedVAxisPolynomial

/-! Literal closed component maps out of the actual closed whole
charts. They are induced by the verified axis and translated
readings, not obtained by assigning abstract P¹ labels. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K]

private theorem closedVAxis_p0 : closedVAxisRead K false 0 (closedVp K) = 0 := by
  change closedVAxisRead K false 0 (MvPolynomial.X false) = _
  rw [closedVAxisRead_selected, map_zero]

private theorem closedVAxis_q0 : closedVAxisRead K true 0 (closedVq K) = 0 := by
  change closedVAxisRead K true 0 (MvPolynomial.X true) = _
  rw [closedVAxisRead_selected, map_zero]

private theorem closedVAxis_p1 : closedVAxisRead K false 1 (closedVp K) = 1 := by
  change closedVAxisRead K false 1 (MvPolynomial.X false) = _
  rw [closedVAxisRead_selected, map_one]

private theorem closedVAxis_q1 : closedVAxisRead K true 1 (closedVq K) = 1 := by
  change closedVAxisRead K true 1 (MvPolynomial.X true) = _
  rw [closedVAxisRead_selected, map_one]

theorem closedVLeftAxis_kills (j : Fin 4) :
    closedVAxisRead K false 0 (closedVPrincipalEquation j.castSucc (closedVp K) (closedVq K)) = 0 := by
  fin_cases j
  · change closedVAxisRead K false 0 (closedVp K*(1-closedVp K^2*closedVq K^3)) = 0
    rw [map_mul, closedVAxis_p0, zero_mul]
  · change closedVAxisRead K false 0 (closedVp K^2*closedVq K*(1-closedVp K*closedVq K^2)) = 0
    rw [map_mul, map_mul, map_pow, closedVAxis_p0, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul]
  · change closedVAxisRead K false 0 (closedVp K^2*closedVq K^2*(closedVq K-1)) = 0
    rw [map_mul, map_mul, map_pow, closedVAxis_p0, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul]
  · change closedVAxisRead K false 0 (closedVp K*closedVq K^2*(1-closedVp K)) = 0
    rw [map_mul, map_mul, closedVAxis_p0, zero_mul, zero_mul]

theorem closedVRightAxis_kills (j : Fin 4) :
    closedVAxisRead K true 0 (closedVPrincipalEquation j.succ (closedVp K) (closedVq K)) = 0 := by
  fin_cases j
  · change closedVAxisRead K true 0 (closedVp K^2*closedVq K*(1-closedVp K*closedVq K^2)) = 0
    rw [map_mul, map_mul, closedVAxis_q0, mul_zero, zero_mul]
  · change closedVAxisRead K true 0 (closedVp K^2*closedVq K^2*(closedVq K-1)) = 0
    rw [map_mul, map_mul, (closedVAxisRead K true 0).map_pow (closedVq K), closedVAxis_q0,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  · change closedVAxisRead K true 0 (closedVp K*closedVq K^2*(1-closedVp K)) = 0
    rw [map_mul, map_mul, map_pow, closedVAxis_q0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  · change closedVAxisRead K true 0 (closedVq K*(1-closedVp K^2*closedVq K)) = 0
    rw [map_mul, closedVAxis_q0, zero_mul]

theorem closedVTranslatedTwo_kills :
    closedVAxisRead K true 1 (closedVPrincipalEquation 2 (closedVp K) (closedVq K)) = 0 := by
  change closedVAxisRead K true 1 (closedVp K^2*closedVq K^2*(closedVq K-1)) = 0
  rw [map_mul, map_sub, closedVAxis_q1, map_one, sub_self, mul_zero]

theorem closedVTranslatedThree_kills :
    closedVAxisRead K false 1 (closedVPrincipalEquation 3 (closedVp K) (closedVq K)) = 0 := by
  change closedVAxisRead K false 1 (closedVp K*closedVq K^2*(1-closedVp K)) = 0
  rw [map_mul, map_sub, closedVAxis_p1, map_one, sub_self, mul_zero]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVBranchFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

omit [CharZero K] in
private theorem closedVActualBranchRead_kills {B : Type u} [CommRing B] (r : Fin 5)
    (f : ClosedVPivotPoly K →+* B) (h : f (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0)
    (x : ClosedVPivotPoly K) (hx : x ∈ Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)}) :
    f x = 0 :=
  RingHom.mem_ker.mp (Ideal.span_le.mpr
    (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact RingHom.mem_ker.mpr h) hx)

def closedVActualBranchRead {B : Type u} [CommRing B] (r : Fin 5) (f : ClosedVPivotPoly K →+* B)
    (h : f (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0) : ClosedVField K c i hi r →+* B :=
  (Ideal.Quotient.lift _ f (closedVActualBranchRead_kills K r f h)).comp
    (closedVActualFibreEquiv K c i hi r).toRingHom

theorem closedVActualBranchRead_poly {B : Type u} [CommRing B] (r : Fin 5)
    (f : ClosedVPivotPoly K →+* B) (h : f (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0)
    (P : ClosedVPivotPoly K) :
    closedVActualBranchRead K c i hi r f h (closedVActualPolynomialRead K c i hi r P) = f P := by
  have hE := closedVActualPolynomialRead_equiv K c i hi r P
  change (Ideal.Quotient.lift _ f (closedVActualBranchRead_kills K r f h)) (closedVActualFibreEquiv K c i hi r (closedVActualPolynomialRead K c i hi r P)) = _
  rw [hE]
  rfl

def closedVActualLeftBranch (j : Fin 4) : ClosedVField K c i hi j.castSucc →+* Polynomial K :=
  closedVActualBranchRead K c i hi j.castSucc (closedVAxisRead K false 0) (closedVLeftAxis_kills K j)

def closedVActualRightBranch (j : Fin 4) : ClosedVField K c i hi j.succ →+* Polynomial K :=
  closedVActualBranchRead K c i hi j.succ (closedVAxisRead K true 0) (closedVRightAxis_kills K j)

def closedVActualTranslatedTwo : ClosedVField K c i hi 2 →+* Polynomial K :=
  closedVActualBranchRead K c i hi 2 (closedVAxisRead K true 1) (closedVTranslatedTwo_kills K)

def closedVActualTranslatedThree : ClosedVField K c i hi 3 →+* Polynomial K :=
  closedVActualBranchRead K c i hi 3 (closedVAxisRead K false 1) (closedVTranslatedThree_kills K)

#print axioms closedVLeftAxis_kills
#print axioms closedVRightAxis_kills
#print axioms closedVTranslatedTwo_kills
#print axioms closedVTranslatedThree_kills
#print axioms closedVActualBranchRead_poly
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
