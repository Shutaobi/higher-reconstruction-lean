import HROriginalKMClosedVTorusCoordinates
import Mathlib.Algebra.Polynomial.Div

/-! A polynomial, not merely coefficient-array, splitting of the
two actual Laurent section spaces in the D5 nilpotent diagram.
The left and right middle sections have exactly one shared constant. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

def closedVReferenceInv : ClosedVReferenceTorus K :=
  IsLocalization.Away.invSelf (S := ClosedVReferenceTorus K) (Polynomial.X : Polynomial K)

theorem closedVReference_mul_inv : closedVReferenceCoord K * closedVReferenceInv K = 1 :=
  IsLocalization.Away.mul_invSelf (S := ClosedVReferenceTorus K) (Polynomial.X : Polynomial K)

def closedVReferenceNegative : Polynomial K →+* ClosedVReferenceTorus K :=
  Polynomial.eval₂RingHom ((closedVReferenceRead K).comp C) (closedVReferenceInv K)

theorem closedVReferenceNegative_C (a : K) :
    closedVReferenceNegative K (C a) = closedVReferenceRead K (C a) := by
  simp only [closedVReferenceNegative, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]

theorem closedVReferenceNegative_X :
    closedVReferenceNegative K X = closedVReferenceInv K := by
  simp only [closedVReferenceNegative, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem closedLaurentFraction_split (n : ℕ) (p : Polynomial K) :
    ∃ A B : Polynomial K, closedVReferenceRead K p * closedVReferenceInv K ^ n =
      closedVReferenceRead K A + closedVReferenceInv K * closedVReferenceNegative K B := by
  induction n generalizing p with
  | zero =>
    exact ⟨p,0,by simp only [pow_zero, mul_one, map_zero, mul_zero, add_zero]⟩
  | succ n ih =>
    obtain ⟨A,B,hB⟩ := ih p.divX
    refine ⟨A,B + C (p.coeff 0) * X ^ n, ?_⟩
    have hdiv := congrArg (closedVReferenceRead K) (Polynomial.X_mul_divX_add p)
    rw [map_add, map_mul] at hdiv
    change closedVReferenceCoord K * closedVReferenceRead K p.divX +
      closedVReferenceRead K (C (p.coeff 0)) = closedVReferenceRead K p at hdiv
    calc
      _ = (closedVReferenceCoord K * closedVReferenceInv K) *
          (closedVReferenceRead K p.divX * closedVReferenceInv K ^ n) +
          closedVReferenceInv K * (closedVReferenceRead K (C (p.coeff 0)) * closedVReferenceInv K ^ n) := by
        rw [← hdiv, pow_succ]
        ring
      _ = closedVReferenceRead K A + closedVReferenceInv K *
          (closedVReferenceNegative K B + closedVReferenceRead K (C (p.coeff 0)) * closedVReferenceInv K ^ n) := by
        rw [closedVReference_mul_inv, one_mul, hB]
        ring
      _ = _ := by rw [map_add, map_mul, map_pow, closedVReferenceNegative_C, closedVReferenceNegative_X]

theorem closedLaurentPolynomial_split (α : ClosedVReferenceTorus K) :
    ∃ A B : Polynomial K, α = closedVReferenceRead K A + closedVReferenceInv K * closedVReferenceNegative K B := by
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (S := ClosedVReferenceTorus K) (Polynomial.X : Polynomial K) α
  have h : (α * closedVReferenceCoord K ^ n) * closedVReferenceInv K ^ n =
      closedVReferenceRead K p * closedVReferenceInv K ^ n :=
    congrArg (fun z : ClosedVReferenceTorus K => z * closedVReferenceInv K ^ n) hp
  rw [mul_assoc α, ← mul_pow, closedVReference_mul_inv, one_pow, mul_one] at h
  obtain ⟨A,B,hs⟩ := closedLaurentFraction_split K n p
  exact ⟨A,B,h.trans hs⟩

theorem closedNilLaurentPolynomial_product_surjective (α β : ClosedVReferenceTorus K) :
    ∃ f A B g : Polynomial K,
      Polynomial.constantCoeff A = Polynomial.constantCoeff B ∧
      closedVReferenceRead K A - closedVReferenceNegative K f = α ∧
      closedVReferenceInv K * closedVReferenceNegative K g - closedVReferenceRead K B = β := by
  obtain ⟨P,Q,hα⟩ := closedLaurentPolynomial_split K α
  obtain ⟨L,M,hβ⟩ := closedLaurentPolynomial_split K β
  let B := -L
  let d := Polynomial.constantCoeff B - Polynomial.constantCoeff P
  refine ⟨C d - X * Q, P + C d, B, M, ?_, ?_, ?_⟩
  · rw [map_add]
    have hd : Polynomial.constantCoeff (C d) = d := by
      change (C d).coeff 0 = d
      rw [Polynomial.coeff_C_zero]
    rw [hd]
    change Polynomial.constantCoeff P + (Polynomial.constantCoeff B - Polynomial.constantCoeff P) = _
    ring
  · rw [hα, (closedVReferenceRead K).map_add P (C d),
      (closedVReferenceNegative K).map_sub (C d) (X * Q),
      (closedVReferenceNegative K).map_mul X Q, closedVReferenceNegative_C, closedVReferenceNegative_X]
    ring
  · rw [hβ]
    change _ - closedVReferenceRead K (-L) = _
    rw [map_neg]
    ring

#print axioms closedLaurentPolynomial_split
#print axioms closedNilLaurentPolynomial_product_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
