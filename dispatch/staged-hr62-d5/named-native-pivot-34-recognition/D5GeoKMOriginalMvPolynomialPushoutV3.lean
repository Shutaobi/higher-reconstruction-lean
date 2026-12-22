import D5GeoKMOriginalMvPolynomialPushoutLift

/-! The original polynomial ambient pushout. Unpack the categorical
cocone into two raw maps only once, then use the independent raw
polynomial and coefficient universal properties. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
universe u
variable (J : Type u)
variable {R A B N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing N]
variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
local notation "Cₐ" => (MvPolynomial.C : A →+* MvPolynomial J A)
local notation "Cₙ" => (MvPolynomial.C : N →+* MvPolynomial J N)
local notation "α" => (originalPolynomialLeftArrow J f)
local notation "β" => (CommRingCat.ofHom g)
variable (P : IsPushout (CommRingCat.ofHom f) β (CommRingCat.ofHom p) (CommRingCat.ofHom m))

private theorem originalPolynomialCocone_condition (s : PushoutCocone α β) :
    ((s.inl.hom : MvPolynomial J A →+* s.pt).comp Cₐ).comp f =
      (s.inr.hom : B →+* s.pt).comp g :=
  congrArg (fun h : CommRingCat.of R ⟶ s.pt => (h.hom : R →+* s.pt)) s.condition

private def originalPolynomialAmbientDesc (s : PushoutCocone α β) : MvPolynomial J N →+* s.pt :=
  originalPolynomialRawLift (T := s.pt) J P
    (s.inl.hom : MvPolynomial J A →+* s.pt) (s.inr.hom : B →+* s.pt) (originalPolynomialCocone_condition J s)

private theorem originalPolynomialAmbientDesc_C (s : PushoutCocone α β) (a : N) :
    originalPolynomialAmbientDesc J P s (Cₙ a) =
      originalPolynomialRawCoeffLift (T := s.pt) J P (s.inl.hom : MvPolynomial J A →+* s.pt)
        (s.inr.hom : B →+* s.pt) (originalPolynomialCocone_condition J s) a :=
  originalPolynomialRawLift_C (T := s.pt) J P _ _ (originalPolynomialCocone_condition J s) a

private theorem originalPolynomialAmbientDesc_X (s : PushoutCocone α β) (j : J) :
    originalPolynomialAmbientDesc J P s (MvPolynomial.X j) = s.inl.hom (MvPolynomial.X j : MvPolynomial J A) :=
  originalPolynomialRawLift_X (T := s.pt) J P _ _ (originalPolynomialCocone_condition J s) j

include P in
private theorem originalPolynomialPushout_square :
    α ≫ CommRingCat.ofHom (MvPolynomial.map p) =
      β ≫ CommRingCat.ofHom (originalPolynomialCoeffToAmbient J m) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.map p (Cₐ (f x)) = Cₙ (m (g x))
  rw [MvPolynomial.map_C]
  exact congrArg Cₙ (congrArg (fun h : CommRingCat.of R ⟶ CommRingCat.of N => h.hom x) P.w)

include P in
theorem originalPolynomialPushout :
    IsPushout α β (CommRingCat.ofHom (MvPolynomial.map p)) (CommRingCat.ofHom (originalPolynomialCoeffToAmbient J m)) := by
  refine ⟨⟨originalPolynomialPushout_square J P⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk (originalPolynomialPushout_square J P)
    (fun s => CommRingCat.ofHom (originalPolynomialAmbientDesc J P s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change originalPolynomialAmbientDesc J P s (MvPolynomial.map p (Cₐ a)) = s.inl.hom (Cₐ a)
      rw [MvPolynomial.map_C, originalPolynomialAmbientDesc_C]
      exact originalPolynomialRawCoeffLift_a (T := s.pt) J P _ _ (originalPolynomialCocone_condition J s) a
    · intro j
      change originalPolynomialAmbientDesc J P s (MvPolynomial.map p (MvPolynomial.X j)) = s.inl.hom (MvPolynomial.X j)
      rw [MvPolynomial.map_X, originalPolynomialAmbientDesc_X]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change originalPolynomialAmbientDesc J P s (Cₙ (m b)) = s.inr.hom b
    rw [originalPolynomialAmbientDesc_C]
    exact originalPolynomialRawCoeffLift_b (T := s.pt) J P _ _ (originalPolynomialCocone_condition J s) b
  · intro s k hA hB
    let o : N →+* s.pt := originalPolynomialRawCoeffLift (T := s.pt) J P
      (s.inl.hom : MvPolynomial J A →+* s.pt) (s.inr.hom : B →+* s.pt) (originalPolynomialCocone_condition J s)
    have hR : CommRingCat.ofHom (k.hom.comp Cₙ) = CommRingCat.ofHom o := by
      apply P.hom_ext
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        have h := congrArg (fun w : CommRingCat.of (MvPolynomial J A) ⟶ s.pt => w.hom (Cₐ a)) hA
        change k.hom (MvPolynomial.map p (Cₐ a)) = s.inl.hom (Cₐ a) at h
        rw [MvPolynomial.map_C] at h
        exact h.trans (originalPolynomialRawCoeffLift_a (T := s.pt) J P _ _ (originalPolynomialCocone_condition J s) a).symm
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro b
        have h := congrArg (fun w : CommRingCat.of B ⟶ s.pt => w.hom b) hB
        exact h.trans (originalPolynomialRawCoeffLift_b (T := s.pt) J P _ _ (originalPolynomialCocone_condition J s) b).symm
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := congrArg (fun w : CommRingCat.of N ⟶ s.pt => w.hom a) hR
      exact h.trans (originalPolynomialAmbientDesc_C J P s a).symm
    · intro j
      have h := congrArg (fun w : CommRingCat.of (MvPolynomial J A) ⟶ s.pt => w.hom (MvPolynomial.X j)) hA
      change k.hom (MvPolynomial.map p (MvPolynomial.X j)) = s.inl.hom (MvPolynomial.X j) at h
      rw [MvPolynomial.map_X] at h
      exact h.trans (originalPolynomialAmbientDesc_X J P s j).symm

#print axioms originalPolynomialPushout
end HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
