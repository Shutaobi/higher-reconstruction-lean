import D5GeoKMOriginalRawRingPushoutRead
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! A raw map out of the polynomial of the actual joined
coefficient ring. There is no bundled PushoutCocone in this file. -/
/- Variables and coefficients have independent universes: in particular
   Fin 4 is allowed over an arbitrary-universe coefficient ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
universe u v
variable {R A B N T : Type (max u v)} [CommRing R] [CommRing A] [CommRing B] [CommRing N] [CommRing T]
variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}

abbrev originalPolynomialLeftArrow (J : Type v) (q : R →+* A) :
    CommRingCat.of R ⟶ CommRingCat.of (MvPolynomial J A) :=
  CommRingCat.ofHom ((MvPolynomial.C : A →+* MvPolynomial J A).comp q)

abbrev originalPolynomialCoeffToAmbient (J : Type v) (m' : B →+* N) : B →+* MvPolynomial J N :=
  (MvPolynomial.C : N →+* MvPolynomial J N).comp m'

variable (J : Type v)
variable (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom p) (CommRingCat.ofHom m))
variable (l : MvPolynomial J A →+* T) (r : B →+* T)
variable (h : (l.comp (MvPolynomial.C : A →+* MvPolynomial J A)).comp f = r.comp g)

abbrev originalPolynomialRawCoeffLift : N →+* T :=
  originalRawRingPushoutRead P (l.comp (MvPolynomial.C : A →+* MvPolynomial J A)) r h

def originalPolynomialRawLift : MvPolynomial J N →+* T :=
  MvPolynomial.eval₂Hom (originalPolynomialRawCoeffLift J P l r h) (fun j : J => l (MvPolynomial.X j))

theorem originalPolynomialRawLift_C (a : N) :
    originalPolynomialRawLift J P l r h (MvPolynomial.C a) = originalPolynomialRawCoeffLift J P l r h a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalPolynomialRawLift_X (j : J) :
    originalPolynomialRawLift J P l r h (MvPolynomial.X j) = l (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalPolynomialRawCoeffLift_a (a : A) :
    originalPolynomialRawCoeffLift J P l r h (p a) = l (MvPolynomial.C a) :=
  originalRawRingPushoutRead_left P (l.comp (MvPolynomial.C : A →+* MvPolynomial J A)) r h a

theorem originalPolynomialRawCoeffLift_b (b : B) :
    originalPolynomialRawCoeffLift J P l r h (m b) = r b :=
  originalRawRingPushoutRead_right P (l.comp (MvPolynomial.C : A →+* MvPolynomial J A)) r h b

#print axioms originalPolynomialRawLift_C
#print axioms originalPolynomialRawLift_X
#print axioms originalPolynomialRawCoeffLift_a
#print axioms originalPolynomialRawCoeffLift_b
end HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
