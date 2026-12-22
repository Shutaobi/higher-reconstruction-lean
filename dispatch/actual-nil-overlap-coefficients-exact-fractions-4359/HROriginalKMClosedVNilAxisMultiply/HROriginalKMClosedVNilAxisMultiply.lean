import HROriginalKMClosedVNodePolynomialPair

/-! Multiplication by a nil generator factors through an axis
whenever that axis equation annihilates the generator. No
cancellation by a nilpotent is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

theorem closedVAxisRestore_C_read (j : Bool) (a : K) :
    closedVAxisRestore K j (C a) = MvPolynomial.C a := by
  simp only [closedVAxisRestore, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem closedVAxisRestore_X_read (j : Bool) :
    closedVAxisRestore K j X = MvPolynomial.X (!j) := by
  simp only [closedVAxisRestore, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem closedVAxisRead_restore (j : Bool) (P : Polynomial K) :
    closedVAxisRead K j 0 (closedVAxisRestore K j P) = P := by
  have h : (closedVAxisRead K j 0).comp (closedVAxisRestore K j) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro a
      change closedVAxisRead K j 0 (closedVAxisRestore K j (C a)) = C a
      rw [closedVAxisRestore_C_read, closedVAxisRead_C]
    · change closedVAxisRead K j 0 (closedVAxisRestore K j X) = X
      rw [closedVAxisRestore_X_read, closedVAxisRead_other]
  exact DFunLike.congr_fun h P

theorem closedVAxisMultiply {B : Type u} [CommRing B] (j : Bool)
    (F : ClosedVPivotPoly K →+* B) (n : B) (hn : n * F (MvPolynomial.X j) = 0)
    (P : ClosedVPivotPoly K) :
    n * F P = n * F (closedVAxisRestore K j (closedVAxisRead K j 0 P)) := by
  let Q := closedVAxisRestore K j (closedVAxisRead K j 0 P)
  have hdiff : P-Q ∈ RingHom.ker (closedVAxisRead K j 0) := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    change closedVAxisRead K j 0 P - closedVAxisRead K j 0
      (closedVAxisRestore K j (closedVAxisRead K j 0 P)) = 0
    rw [closedVAxisRead_restore, sub_self]
  rw [closedVAxisRead_ker] at hdiff
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hdiff
  change P-Q = (MvPolynomial.X j - MvPolynomial.C 0) * t at ht
  rw [map_zero, sub_zero] at ht
  have h : n * F (P-Q) = 0 := by rw [ht, map_mul, ← mul_assoc, hn, zero_mul]
  rwa [map_sub, mul_sub, sub_eq_zero] at h

#print axioms closedVAxisRead_restore
#print axioms closedVAxisMultiply
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
