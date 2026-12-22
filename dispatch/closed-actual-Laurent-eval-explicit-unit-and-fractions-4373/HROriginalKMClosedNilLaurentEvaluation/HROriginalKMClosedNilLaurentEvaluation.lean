import HROriginalKMClosedNilLaurentPolynomialCech

/-! Evaluation of the univariate Laurent coefficient at an actual
unit. Both signs of the variable are read, so the later Cech
transitions retain their specified directions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C X)
universe u
variable (K : Type u) [Field K] {B : Type u} [CommRing B]
variable (k : K →+* B) (x : B) (hx : IsUnit x)

include hx in
private theorem closedNilLaurentEval_mark : IsUnit (Polynomial.eval₂RingHom k x X) := by
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hx

def closedNilLaurentEval : ClosedVReferenceTorus K →+* B :=
  IsLocalization.Away.lift (g := Polynomial.eval₂RingHom k x) X (closedNilLaurentEval_mark K k x hx)

theorem closedNilLaurentEval_read (P : Polynomial K) :
    closedNilLaurentEval K k x hx (closedVReferenceRead K P) = Polynomial.eval₂RingHom k x P :=
  IsLocalization.Away.lift_eq (S := ClosedVReferenceTorus K) X (closedNilLaurentEval_mark K k x hx) P

theorem closedNilLaurentEval_X : closedNilLaurentEval K k x hx (closedVReferenceCoord K) = x := by
  rw [closedVReferenceCoord, closedNilLaurentEval_read, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem closedNilLaurentEval_inv (y : B) (hxy : x*y=1) :
    closedNilLaurentEval K k x hx (closedVReferenceInv K) = y := by
  let Φ := closedNilLaurentEval K k x hx
  have h := congrArg Φ (closedVReference_mul_inv K)
  rw [Φ.map_mul, Φ.map_one] at h
  change closedNilLaurentEval K k x hx (closedVReferenceCoord K) * Φ (closedVReferenceInv K) = 1 at h
  rw [closedNilLaurentEval_X] at h
  exact hx.mul_left_cancel (h.trans hxy.symm)

theorem closedNilLaurentEval_negative (y : B) (hxy : x*y=1) (P : Polynomial K) :
    closedNilLaurentEval K k x hx (closedVReferenceNegative K P) = Polynomial.eval₂RingHom k y P := by
  have h : (closedNilLaurentEval K k x hx).comp (closedVReferenceNegative K) =
      Polynomial.eval₂RingHom k y := by
    apply Polynomial.ringHom_ext
    · intro a
      change closedNilLaurentEval K k x hx (closedVReferenceNegative K (C a)) =
        Polynomial.eval₂RingHom k y (C a)
      rw [closedVReferenceNegative_C, closedNilLaurentEval_read]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · change closedNilLaurentEval K k x hx (closedVReferenceNegative K X) = Polynomial.eval₂RingHom k y X
      rw [closedVReferenceNegative_X, closedNilLaurentEval_inv K k x hx y hxy,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact DFunLike.congr_fun h P

#print axioms closedNilLaurentEval_read
#print axioms closedNilLaurentEval_inv
#print axioms closedNilLaurentEval_negative
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
