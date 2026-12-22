import D5GeoKMOriginalMvPolynomialPushoutLift

/-! The base change of the original polynomial ambient represents
the actual coefficient pushout with the independent named variables. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
open CategoryTheory CategoryTheory.Limits
universe u
variable (J : Type u)
variable {R A B N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing N]
variable {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
local notation "Cₐ" => (MvPolynomial.C : A →+* MvPolynomial J A)
local notation "Cₙ" => (MvPolynomial.C : N →+* MvPolynomial J N)
local notation "α" => (originalPolynomialLeftArrow J f)
local notation "β" => (CommRingCat.ofHom g)
variable (P : IsPushout (CommRingCat.ofHom f) β (CommRingCat.ofHom p) (CommRingCat.ofHom m))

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
    (fun s => CommRingCat.ofHom (originalPolynomialPushoutLift J P s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change originalPolynomialPushoutLift J P s (MvPolynomial.map p (Cₐ a)) = s.inl.hom (Cₐ a)
      rw [MvPolynomial.map_C, originalPolynomialPushoutLift_C, originalPolynomialCoeffLift_a]
    · intro j
      change originalPolynomialPushoutLift J P s (MvPolynomial.map p (MvPolynomial.X j)) = s.inl.hom (MvPolynomial.X j)
      rw [MvPolynomial.map_X, originalPolynomialPushoutLift_X]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change originalPolynomialPushoutLift J P s (Cₙ (m b)) = s.inr.hom b
    rw [originalPolynomialPushoutLift_C, originalPolynomialCoeffLift_b]
  · intro s k hA hB
    have hR : CommRingCat.ofHom (k.hom.comp Cₙ) = CommRingCat.ofHom (originalPolynomialCoeffLift J P s) := by
      apply P.hom_ext
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        have h := congrArg (fun w : CommRingCat.of (MvPolynomial J A) ⟶ s.pt => w.hom (Cₐ a)) hA
        change k.hom (MvPolynomial.map p (Cₐ a)) = s.inl.hom (Cₐ a) at h
        rw [MvPolynomial.map_C] at h
        exact h.trans (originalPolynomialCoeffLift_a J P s a).symm
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro b
        have h := congrArg (fun w : CommRingCat.of B ⟶ s.pt => w.hom b) hB
        exact h.trans (originalPolynomialCoeffLift_b J P s b).symm
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := congrArg (fun w : CommRingCat.of N ⟶ s.pt => w.hom a) hR
      exact h.trans (originalPolynomialPushoutLift_C J P s a).symm
    · intro j
      have h := congrArg (fun w : CommRingCat.of (MvPolynomial J A) ⟶ s.pt => w.hom (MvPolynomial.X j)) hA
      change k.hom (MvPolynomial.map p (MvPolynomial.X j)) = s.inl.hom (MvPolynomial.X j) at h
      rw [MvPolynomial.map_X] at h
      exact h.trans (originalPolynomialPushoutLift_X J P s j).symm

#print axioms originalPolynomialPushout
end HigherReconstruction.D5Contact.HROriginalMvPolynomialPushout
