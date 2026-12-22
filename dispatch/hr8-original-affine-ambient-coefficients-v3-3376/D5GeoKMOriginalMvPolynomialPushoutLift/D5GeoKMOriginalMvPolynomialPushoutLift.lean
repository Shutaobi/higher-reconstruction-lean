import D5GeoKMNamedPrincipalLocalizationPushout
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Base-change of an actual polynomial ambient: construct the
unique map by the actual coefficient pushout and the old independent
polynomial variables. Chart rings stay abstract in this step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
open CategoryTheory CategoryTheory.Limits
universe u
variable (J : Type u)
variable {R A B N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing N]
variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
local notation "Cₐ" => (MvPolynomial.C : A →+* MvPolynomial J A)
local notation "Cₙ" => (MvPolynomial.C : N →+* MvPolynomial J N)
abbrev originalPolynomialLeftArrow (J : Type u) (q : R →+* A) :
    CommRingCat.of R ⟶ CommRingCat.of (MvPolynomial J A) :=
  CommRingCat.ofHom ((MvPolynomial.C : A →+* MvPolynomial J A).comp q)

abbrev originalPolynomialCoeffToAmbient (J : Type u) (m' : B →+* N) : B →+* MvPolynomial J N :=
  (MvPolynomial.C : N →+* MvPolynomial J N).comp m'

local notation "α" => (originalPolynomialLeftArrow J f)
local notation "β" => (CommRingCat.ofHom g)
variable (P : IsPushout (CommRingCat.ofHom f) β (CommRingCat.ofHom p) (CommRingCat.ofHom m))

private theorem polyCoeffLift_square (s : PushoutCocone α β) :
    CommRingCat.ofHom f ≫ CommRingCat.ofHom (s.inl.hom.comp Cₐ) = CommRingCat.ofHom g ≫ s.inr :=
  CommRingCat.hom_ext (congrArg (fun h : CommRingCat.of R ⟶ s.pt => h.hom) s.condition)

def originalPolynomialCoeffLift (s : PushoutCocone α β) : N →+* s.pt :=
  (P.desc (CommRingCat.ofHom (s.inl.hom.comp Cₐ)) s.inr (polyCoeffLift_square J s)).hom

theorem originalPolynomialCoeffLift_a (s : PushoutCocone α β) (a : A) :
    originalPolynomialCoeffLift J P s (p a) = s.inl.hom (MvPolynomial.C a) :=
  congrArg (fun h : CommRingCat.of A ⟶ s.pt => h.hom a) (P.inl_desc _ _ (polyCoeffLift_square J s))

theorem originalPolynomialCoeffLift_b (s : PushoutCocone α β) (b : B) :
    originalPolynomialCoeffLift J P s (m b) = s.inr.hom b :=
  congrArg (fun h : CommRingCat.of B ⟶ s.pt => h.hom b) (P.inr_desc _ _ (polyCoeffLift_square J s))

def originalPolynomialPushoutLift (s : PushoutCocone α β) : MvPolynomial J N →+* s.pt :=
  MvPolynomial.eval₂Hom (originalPolynomialCoeffLift J P s) (fun j : J => s.inl.hom (MvPolynomial.X j))

theorem originalPolynomialPushoutLift_C (s : PushoutCocone α β) (a : N) :
    originalPolynomialPushoutLift J P s (Cₙ a) = originalPolynomialCoeffLift J P s a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalPolynomialPushoutLift_X (s : PushoutCocone α β) (j : J) :
    originalPolynomialPushoutLift J P s (MvPolynomial.X j) = s.inl.hom (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

#print axioms originalPolynomialCoeffLift_a
#print axioms originalPolynomialCoeffLift_b
#print axioms originalPolynomialPushoutLift_C
#print axioms originalPolynomialPushoutLift_X
end HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
