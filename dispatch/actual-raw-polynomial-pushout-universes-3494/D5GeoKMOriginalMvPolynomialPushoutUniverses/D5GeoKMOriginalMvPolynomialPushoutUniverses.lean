import D5GeoKMOriginalMvPolynomialPushoutUniversesLift
import D5GeoKMOriginalRawRingPushoutWitness

/-! Coefficient base change for the original polynomial ambient.
All generator and uniqueness proofs use only raw RingHom into an
explicit common target; the CommRingCat wrapper is generic. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
universe u v
variable (J : Type v)
variable {R A B N : Type (max u v)} [CommRing R] [CommRing A] [CommRing B] [CommRing N]
variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
local notation "Cₐ" => (MvPolynomial.C : A →+* MvPolynomial J A)
local notation "Cₙ" => (MvPolynomial.C : N →+* MvPolynomial J N)
variable (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom p) (CommRingCat.ofHom m))

def originalPolynomialPushout_raw :
    OriginalRawPushoutWitness ((MvPolynomial.C : A →+* MvPolynomial J A).comp f) g
      (MvPolynomial.map p : MvPolynomial J A →+* MvPolynomial J N) (originalPolynomialCoeffToAmbient J m) where
  square := by
    apply RingHom.ext
    intro x
    change MvPolynomial.map p (Cₐ (f x)) = Cₙ (m (g x))
    rw [MvPolynomial.map_C]
    exact congrArg Cₙ (congrArg (fun h : CommRingCat.of R ⟶ CommRingCat.of N => h.hom x) P.w)
  desc := fun T _ a b h => originalPolynomialRawLift (T := T) J P a b h
  desc_left := by
    intro T inst a b h
    apply MvPolynomial.ringHom_ext
    · intro x
      change originalPolynomialRawLift (T := T) J P a b h (MvPolynomial.map p (Cₐ x)) = a (Cₐ x)
      rw [MvPolynomial.map_C, originalPolynomialRawLift_C, originalPolynomialRawCoeffLift_a]
    · intro j
      change originalPolynomialRawLift (T := T) J P a b h (MvPolynomial.map p (MvPolynomial.X j)) = a (MvPolynomial.X j)
      rw [MvPolynomial.map_X, originalPolynomialRawLift_X]
  desc_right := by
    intro T inst a b h
    apply RingHom.ext
    intro x
    change originalPolynomialRawLift (T := T) J P a b h (Cₙ (m x)) = b x
    rw [originalPolynomialRawLift_C, originalPolynomialRawCoeffLift_b]
  desc_unique := by
    intro T inst a b h k hA hB
    let o : N →+* T := originalPolynomialRawCoeffLift (T := T) J P a b h
    have hR : CommRingCat.ofHom (k.comp Cₙ) = CommRingCat.ofHom o := by
      apply P.hom_ext
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        have y : k (MvPolynomial.map p (Cₐ x)) = a (Cₐ x) := DFunLike.congr_fun hA (Cₐ x)
        rw [MvPolynomial.map_C] at y
        exact y.trans (originalPolynomialRawCoeffLift_a (T := T) J P a b h x).symm
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        have y : k (Cₙ (m x)) = b x := DFunLike.congr_fun hB x
        exact y.trans (originalPolynomialRawCoeffLift_b (T := T) J P a b h x).symm
    apply MvPolynomial.ringHom_ext
    · intro x
      have y := congrArg (fun q : CommRingCat.of N ⟶ CommRingCat.of T => q.hom x) hR
      exact y.trans (originalPolynomialRawLift_C (T := T) J P a b h x).symm
    · intro j
      have y : k (MvPolynomial.map p (MvPolynomial.X j)) = a (MvPolynomial.X j) :=
        DFunLike.congr_fun hA (MvPolynomial.X j)
      rw [MvPolynomial.map_X] at y
      exact y.trans (originalPolynomialRawLift_X (T := T) J P a b h j).symm

include P in
theorem originalPolynomialPushout :
    IsPushout (originalPolynomialLeftArrow J f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom (MvPolynomial.map p)) (CommRingCat.ofHom (originalPolynomialCoeffToAmbient J m)) :=
  (originalPolynomialPushout_raw J P).isPushout

#print axioms originalPolynomialPushout_raw
#print axioms originalPolynomialPushout
end HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
