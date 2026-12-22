import D5GeoKMOriginalPushoutFactoredReader
import D5GeoKMNamedPrincipalLocalizationPushout
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Base-change of an actual polynomial ambient: construct the
unique map by the actual coefficient pushout and the old independent
polynomial variables. Chart rings stay abstract in this step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.HROriginalPushoutFactoredReader
universe u
variable (J : Type u)
variable {R A B N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing N]
variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
local notation "Cₐ" => (MvPolynomial.C : A →+* MvPolynomial J A)
local notation "Cₙ" => (MvPolynomial.C : N →+* MvPolynomial J N)
abbrev originalPolynomialLeftArrow (J : Type u) (q : R →+* A) :
    CommRingCat.of R ⟶ CommRingCat.of (MvPolynomial J A) :=
  CommRingCat.ofHom q ≫ CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial J A)

abbrev originalPolynomialCoeffToAmbient (J : Type u) (m' : B →+* N) : B →+* MvPolynomial J N :=
  (MvPolynomial.C : N →+* MvPolynomial J N).comp m'

local notation "α" => (originalPolynomialLeftArrow J f)
local notation "β" => (CommRingCat.ofHom g)
variable (P : IsPushout (CommRingCat.ofHom f) β (CommRingCat.ofHom p) (CommRingCat.ofHom m))

def originalPolynomialCoeffLiftCat (s : PushoutCocone α β) : CommRingCat.of N ⟶ s.pt :=
  pushoutFactoredReader (C := CommRingCat.{u})
    (R := CommRingCat.of R) (A := CommRingCat.of A) (B := CommRingCat.of B)
    (N := CommRingCat.of N) (Z := CommRingCat.of (MvPolynomial J A))
    (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g)
    (p := CommRingCat.ofHom p) (m := CommRingCat.ofHom m)
    P (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial J A)) s

def originalPolynomialCoeffLift (s : PushoutCocone α β) : N →+* s.pt :=
  let F : CommRingCat.of N ⟶ s.pt := originalPolynomialCoeffLiftCat J P s
  (F.hom : N →+* s.pt)

theorem originalPolynomialCoeffLift_a (s : PushoutCocone α β) (a : A) :
    originalPolynomialCoeffLift J P s (p a) = (s.inl.hom : MvPolynomial J A →+* s.pt) (Cₐ a) := by
  have h : CommRingCat.ofHom p ≫ originalPolynomialCoeffLiftCat J P s = CommRingCat.ofHom Cₐ ≫ s.inl :=
    pushoutFactoredReader_left (C := CommRingCat.{u})
      (R := CommRingCat.of R) (A := CommRingCat.of A) (B := CommRingCat.of B)
      (N := CommRingCat.of N) (Z := CommRingCat.of (MvPolynomial J A))
      (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g)
      (p := CommRingCat.ofHom p) (m := CommRingCat.ofHom m)
      P (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial J A)) s
  exact congrArg (fun h : CommRingCat.of A ⟶ s.pt => (h.hom : A →+* s.pt) a) h

theorem originalPolynomialCoeffLift_b (s : PushoutCocone α β) (b : B) :
    originalPolynomialCoeffLift J P s (m b) = (s.inr.hom : B →+* s.pt) b := by
  have h : CommRingCat.ofHom m ≫ originalPolynomialCoeffLiftCat J P s = s.inr :=
    pushoutFactoredReader_right (C := CommRingCat.{u})
      (R := CommRingCat.of R) (A := CommRingCat.of A) (B := CommRingCat.of B)
      (N := CommRingCat.of N) (Z := CommRingCat.of (MvPolynomial J A))
      (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g)
      (p := CommRingCat.ofHom p) (m := CommRingCat.ofHom m)
      P (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial J A)) s
  exact congrArg (fun h : CommRingCat.of B ⟶ s.pt => (h.hom : B →+* s.pt) b) h

def originalPolynomialPushoutLift (s : PushoutCocone α β) : MvPolynomial J N →+* s.pt :=
  let t : N →+* s.pt := originalPolynomialCoeffLift J P s
  let v : J → s.pt := fun j => (s.inl.hom : MvPolynomial J A →+* s.pt) (MvPolynomial.X j : MvPolynomial J A)
  MvPolynomial.eval₂Hom t v

theorem originalPolynomialPushoutLift_C (s : PushoutCocone α β) (a : N) :
    originalPolynomialPushoutLift J P s (Cₙ a) = originalPolynomialCoeffLift J P s a := by
  change MvPolynomial.eval₂Hom (originalPolynomialCoeffLift J P s)
    (fun j : J => (s.inl.hom : MvPolynomial J A →+* s.pt) (MvPolynomial.X j : MvPolynomial J A)) (Cₙ a) =
      originalPolynomialCoeffLift J P s a
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem originalPolynomialPushoutLift_X (s : PushoutCocone α β) (j : J) :
    originalPolynomialPushoutLift J P s (MvPolynomial.X j) = (s.inl.hom : MvPolynomial J A →+* s.pt) (MvPolynomial.X j : MvPolynomial J A) := by
  change MvPolynomial.eval₂Hom (originalPolynomialCoeffLift J P s)
    (fun t : J => (s.inl.hom : MvPolynomial J A →+* s.pt) (MvPolynomial.X t : MvPolynomial J A))
    (MvPolynomial.X j : MvPolynomial J N) =
      (s.inl.hom : MvPolynomial J A →+* s.pt) (MvPolynomial.X j : MvPolynomial J A)
  exact MvPolynomial.eval₂Hom_X' _ _ _

#print axioms originalPolynomialCoeffLift_a
#print axioms originalPolynomialCoeffLift_b
#print axioms originalPolynomialPushoutLift_C
#print axioms originalPolynomialPushoutLift_X
end HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
