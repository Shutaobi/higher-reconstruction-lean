import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial

/-! The exact affine translation p ↦ v+b preserves the coefficient
ring. Its inverse sends v to p-b, with literal X and C reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R]

def actualWallPolynomialTranslate (b : R) : Polynomial R ≃+* Polynomial R := by
  let f := Polynomial.eval₂RingHom (Polynomial.C : R →+* Polynomial R)
    (Polynomial.X + Polynomial.C b)
  let g := Polynomial.eval₂RingHom (Polynomial.C : R →+* Polynomial R)
    (Polynomial.X - Polynomial.C b)
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro a
      simp [f,g]
    · simp [f,g]
  · apply Polynomial.ringHom_ext
    · intro a
      simp [f,g]
    · simp [f,g]

theorem actualWallPolynomialTranslate_C (b a : R) :
    actualWallPolynomialTranslate b (Polynomial.C a) = Polynomial.C a := by
  change Polynomial.eval₂ Polynomial.C (Polynomial.X+Polynomial.C b) (Polynomial.C a) = _
  exact Polynomial.eval₂_C _ _

theorem actualWallPolynomialTranslate_X (b : R) :
    actualWallPolynomialTranslate b Polynomial.X = Polynomial.X+Polynomial.C b := by
  change Polynomial.eval₂ Polynomial.C (Polynomial.X+Polynomial.C b) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

#print axioms actualWallPolynomialTranslate_C
#print axioms actualWallPolynomialTranslate_X
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
