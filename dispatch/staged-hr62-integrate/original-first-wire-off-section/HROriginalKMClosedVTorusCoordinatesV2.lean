import HROriginalKMClosedVSpecializationRatio
import HROriginalKMClosedVPolynomial
import Mathlib.RingTheory.Localization.Away.Basic

/-! The precise solution of both retained wire equations when v=pq
is invertible. The ring on the receiving side is K[v,v⁻¹] with
the literal variable v, not a normalization of the whole fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

abbrev ClosedVReferenceTorus := Localization.Away (Polynomial.X : Polynomial K)

def closedVReferenceRead : Polynomial K →+* ClosedVReferenceTorus K :=
  algebraMap _ _

def closedVReferenceCoord : ClosedVReferenceTorus K :=
  closedVReferenceRead K Polynomial.X

def closedVReferencePower (n : ℤ) : ClosedVReferenceTorus K :=
  selfZPow (Polynomial.X : Polynomial K) (ClosedVReferenceTorus K) n

theorem closedVReferencePower_add (n m : ℤ) :
    closedVReferencePower K (n+m) = closedVReferencePower K n * closedVReferencePower K m :=
  selfZPow_add _ _

theorem closedVReferencePower_nat (n : ℕ) :
    closedVReferencePower K (n : ℤ) = closedVReferenceCoord K ^ n :=
  selfZPow_natCast _ _ n

def closedVReferenceP (r : Fin 5) : ClosedVReferenceTorus K :=
  closedVReferencePower K ((3 : ℤ) - (r.val : ℤ))

def closedVReferenceQ (r : Fin 5) : ClosedVReferenceTorus K :=
  closedVReferencePower K ((r.val : ℤ) - 2)

theorem closedVReference_pq (r : Fin 5) :
    closedVReferenceP K r * closedVReferenceQ K r = closedVReferenceCoord K := by
  rw [closedVReferenceP, closedVReferenceQ, ← closedVReferencePower_add,
    show (3 : ℤ) - (r.val : ℤ) + ((r.val : ℤ) - 2) = ((1 : ℕ) : ℤ) by omega,
    closedVReferencePower_nat, pow_one]

theorem closedVReference_p_equation (r : Fin 5) :
    closedVReferenceP K r * closedVReferenceCoord K ^ r.val = closedVReferenceCoord K ^ 3 := by
  rw [closedVReferenceP, ← closedVReferencePower_nat K r.val, ← closedVReferencePower_add,
    sub_add_cancel]
  exact closedVReferencePower_nat K 3

theorem closedVReference_q_equation (r : Fin 5) :
    closedVReferenceQ K r * closedVReferenceCoord K ^ (4-r.val) = closedVReferenceCoord K ^ 2 := by
  have h := r.isLt
  rw [closedVReferenceQ, ← closedVReferencePower_nat K (4-r.val), ← closedVReferencePower_add,
    show (r.val : ℤ) - 2 + ((4-r.val : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by omega,
    closedVReferencePower_nat]

def closedVToTorusPoly (r : Fin 5) : ClosedVPivotPoly K →+* ClosedVReferenceTorus K :=
  MvPolynomial.eval₂Hom ((closedVReferenceRead K).comp Polynomial.C)
    (fun j => if j then closedVReferenceQ K r else closedVReferenceP K r)

theorem closedVToTorusPoly_C (r : Fin 5) (a : K) :
    closedVToTorusPoly K r (MvPolynomial.C a) = closedVReferenceRead K (Polynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem closedVToTorusPoly_p (r : Fin 5) :
    closedVToTorusPoly K r (closedVp K) = closedVReferenceP K r :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem closedVToTorusPoly_q (r : Fin 5) :
    closedVToTorusPoly K r (closedVq K) = closedVReferenceQ K r :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem closedVToTorusPoly_v (r : Fin 5) :
    closedVToTorusPoly K r (closedVv K) = closedVReferenceCoord K := by
  rw [closedVv, map_mul, closedVToTorusPoly_p, closedVToTorusPoly_q, closedVReference_pq]

theorem closedVToTorusPoly_kills (r : Fin 5) :
    closedVDoubleEquationIdeal r (closedVp K) (closedVq K) ≤ RingHom.ker (closedVToTorusPoly K r) := by
  apply Ideal.span_le.mpr
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | h
  · apply RingHom.mem_ker.mpr
    change closedVToTorusPoly K r (closedVq K * closedVv K ^ (4-r.val) - closedVv K ^ 2) = 0
    rw [map_sub, map_mul, map_pow, map_pow, closedVToTorusPoly_q, closedVToTorusPoly_v,
      closedVReference_q_equation, sub_self]
  · rw [Set.mem_singleton_iff.mp h]
    apply RingHom.mem_ker.mpr
    change closedVToTorusPoly K r (closedVp K * closedVv K ^ r.val - closedVv K ^ 3) = 0
    rw [map_sub, map_mul, map_pow, map_pow, closedVToTorusPoly_p, closedVToTorusPoly_v,
      closedVReference_p_equation, sub_self]

theorem closedVReferenceTorus_domain : IsDomain (ClosedVReferenceTorus K) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (ClosedVReferenceTorus K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show (Polynomial.X : Polynomial K) ≠ 0 from Polynomial.X_ne_zero))

#print axioms closedVReference_pq
#print axioms closedVReference_p_equation
#print axioms closedVReference_q_equation
#print axioms closedVToTorusPoly_kills
#print axioms closedVReferenceTorus_domain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
