import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic

/-! Localizing an affine frame polynomial ring at its literal coefficient
p gives that same marked polynomial frame over R[p⁻¹]. The isomorphism
is formed by the two localization and polynomial universal properties,
and is verified on the original whole ambient ring, before cutting any
graph ideal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawAmbientCoeffAway

universe u v w
variable (ι : Type w) {R : Type u} [CommRing R] (p : R)

def denominator : MvPolynomial ι R := MvPolynomial.C p

abbrev WholeAway := Localization.Away (denominator ι p)

def wholeRead : MvPolynomial ι R →+* WholeAway ι p := algebraMap _ _

variable {S : Type v} [CommRing S] [Algebra R S] [IsLocalization.Away p S]

private theorem mappedCoefficient_isUnit :
    IsUnit (MvPolynomial.map (algebraMap R S) (denominator ι p)) := by
  rw [denominator, MvPolynomial.map_C]
  exact IsUnit.map MvPolynomial.C (IsLocalization.Away.algebraMap_isUnit (S := S) p)

def toCoefficientPolynomial : WholeAway ι p →+* MvPolynomial ι S :=
  IsLocalization.Away.lift (S := WholeAway ι p) (g := MvPolynomial.map (algebraMap R S))
    (denominator ι p) (mappedCoefficient_isUnit ι p)

theorem toCoefficientPolynomial_read (a : MvPolynomial ι R) :
    toCoefficientPolynomial (S := S) ι p (wholeRead ι p a) = MvPolynomial.map (algebraMap R S) a :=
  IsLocalization.Away.lift_eq (S := WholeAway ι p) (g := MvPolynomial.map (algebraMap R S))
    (denominator ι p) (mappedCoefficient_isUnit ι p) a

private def coefficientBack : S →+* WholeAway ι p :=
  IsLocalization.Away.lift (S := S) (g := (wholeRead ι p).comp MvPolynomial.C) p
    (IsLocalization.Away.algebraMap_isUnit (S := WholeAway ι p) (denominator ι p))

private theorem coefficientBack_base (a : R) :
    coefficientBack ι p (algebraMap R S a) = wholeRead ι p (MvPolynomial.C a) :=
  IsLocalization.Away.lift_eq (S := S) (g := (wholeRead ι p).comp MvPolynomial.C) p
    (IsLocalization.Away.algebraMap_isUnit (S := WholeAway ι p) (denominator ι p)) a

def fromCoefficientPolynomial : MvPolynomial ι S →+* WholeAway ι p :=
  MvPolynomial.eval₂Hom (coefficientBack ι p) (fun j => wholeRead ι p (MvPolynomial.X j))

private theorem fromCoefficientPolynomial_C (a : S) :
    fromCoefficientPolynomial ι p (MvPolynomial.C a) = coefficientBack ι p a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem fromCoefficientPolynomial_X (j : ι) :
    fromCoefficientPolynomial (S := S) ι p (MvPolynomial.X j) = wholeRead ι p (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem coefficientBack_roundtrip :
    (toCoefficientPolynomial ι p).comp (coefficientBack ι p : S →+* WholeAway ι p) = MvPolynomial.C := by
  apply IsLocalization.ringHom_ext (Submonoid.powers p)
  apply RingHom.ext
  intro a
  change toCoefficientPolynomial (S := S) ι p (coefficientBack ι p (algebraMap R S a)) =
    MvPolynomial.C (algebraMap R S a)
  rw [coefficientBack_base, toCoefficientPolynomial_read, MvPolynomial.map_C]

private theorem coefficientPolynomial_roundtrip :
    (toCoefficientPolynomial ι p).comp (fromCoefficientPolynomial (S := S) ι p) =
      RingHom.id (MvPolynomial ι S) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change toCoefficientPolynomial (S := S) ι p (fromCoefficientPolynomial ι p (MvPolynomial.C a)) =
      MvPolynomial.C a
    rw [fromCoefficientPolynomial_C]
    exact DFunLike.congr_fun (coefficientBack_roundtrip (S := S) ι p) a
  · intro j
    change toCoefficientPolynomial (S := S) ι p (fromCoefficientPolynomial ι p (MvPolynomial.X j)) =
      MvPolynomial.X j
    rw [fromCoefficientPolynomial_X, toCoefficientPolynomial_read, MvPolynomial.map_X]

private theorem wholeAway_roundtrip :
    (fromCoefficientPolynomial ι p).comp (toCoefficientPolynomial (S := S) ι p) =
      RingHom.id (WholeAway ι p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator ι p))
  apply MvPolynomial.ringHom_ext
  · intro a
    change fromCoefficientPolynomial (S := S) ι p (toCoefficientPolynomial ι p
      (wholeRead ι p (MvPolynomial.C a))) = wholeRead ι p (MvPolynomial.C a)
    rw [toCoefficientPolynomial_read, MvPolynomial.map_C, fromCoefficientPolynomial_C, coefficientBack_base]
  · intro j
    change fromCoefficientPolynomial (S := S) ι p (toCoefficientPolynomial ι p
      (wholeRead ι p (MvPolynomial.X j))) = wholeRead ι p (MvPolynomial.X j)
    rw [toCoefficientPolynomial_read, MvPolynomial.map_X, fromCoefficientPolynomial_X]

def equiv : WholeAway ι p ≃+* MvPolynomial ι S :=
  RingEquiv.ofRingHom (toCoefficientPolynomial ι p) (fromCoefficientPolynomial ι p)
    (coefficientPolynomial_roundtrip ι p) (wholeAway_roundtrip ι p)

theorem equiv_read (a : MvPolynomial ι R) :
    equiv (S := S) ι p (wholeRead ι p a) = MvPolynomial.map (algebraMap R S) a :=
  toCoefficientPolynomial_read ι p a

#print axioms toCoefficientPolynomial_read
#print axioms equiv_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawAmbientCoeffAway
