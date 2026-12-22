import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Localization.Away.Basic

/-! A principal localization along a specified ring homomorphism is
a genuine pushout. No flatness, rewrite of a dependent denominator,
or assumption that a closed image commutes with base change occurs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange

open CategoryTheory CategoryTheory.Limits
universe u
variable {A N : Type u} [CommRing A] [CommRing N]
variable (f : A →+* N) (x : A)

def localizeAlong : Localization.Away x →+* Localization.Away (f x) :=
  IsLocalization.Away.lift (S := Localization.Away x)
    (g := (algebraMap N (Localization.Away (f x))).comp f) x
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f x)) (f x))

theorem localizeAlong_read (z : A) :
    localizeAlong f x (algebraMap A (Localization.Away x) z) =
      algebraMap N (Localization.Away (f x)) (f z) :=
  IsLocalization.Away.lift_eq (S := Localization.Away x)
    (g := (algebraMap N (Localization.Away (f x))).comp f) x
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f x)) (f x)) z

def principalBase : CommRingCat.of A ⟶ CommRingCat.of (Localization.Away x) :=
  CommRingCat.ofHom (algebraMap A (Localization.Away x))
def principalTarget : CommRingCat.of N ⟶ CommRingCat.of (Localization.Away (f x)) :=
  CommRingCat.ofHom (algebraMap N (Localization.Away (f x)))

theorem localizeAlong_square :
    principalBase x ≫ CommRingCat.ofHom (localizeAlong f x) =
      CommRingCat.ofHom f ≫ principalTarget f x := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact localizeAlong_read f x z

private theorem principalCocone_reads
    (s : PushoutCocone (principalBase x) (CommRingCat.ofHom f)) (z : A) :
    s.inl.hom (algebraMap A (Localization.Away x) z) = s.inr.hom (f z) :=
  congrArg (fun h : CommRingCat.of A ⟶ s.pt => h.hom z) s.condition

private theorem principalCocone_unit
    (s : PushoutCocone (principalBase x) (CommRingCat.ofHom f)) :
    IsUnit (s.inr.hom (f x)) := by
  rw [← principalCocone_reads f x s x]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).map s.inl.hom

private def principalCocone_lift
    (s : PushoutCocone (principalBase x) (CommRingCat.ofHom f)) :
    Localization.Away (f x) →+* s.pt :=
  IsLocalization.Away.lift (S := Localization.Away (f x))
    (g := s.inr.hom) (f x) (principalCocone_unit f x s)

private theorem principalCocone_lift_read
    (s : PushoutCocone (principalBase x) (CommRingCat.ofHom f)) (z : N) :
    principalCocone_lift f x s (algebraMap N (Localization.Away (f x)) z) = s.inr.hom z :=
  IsLocalization.Away.lift_eq (S := Localization.Away (f x))
    (g := s.inr.hom) (f x) (principalCocone_unit f x s) z

theorem principalLocalization_isPushout :
    IsPushout (principalBase x) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (localizeAlong f x)) (principalTarget f x) := by
  refine ⟨⟨localizeAlong_square f x⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk (localizeAlong_square f x)
    (fun s => CommRingCat.ofHom (principalCocone_lift f x s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro z
    change principalCocone_lift f x s (localizeAlong f x
      (algebraMap A (Localization.Away x) z)) = s.inl.hom (algebraMap A (Localization.Away x) z)
    rw [localizeAlong_read, principalCocone_lift_read, principalCocone_reads]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact principalCocone_lift_read f x s z
  · intro s m _ hm
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (f x))
    apply RingHom.ext
    intro z
    have hz : m.hom (algebraMap N (Localization.Away (f x)) z) = s.inr.hom z :=
      congrArg (fun h : CommRingCat.of N ⟶ s.pt => h.hom z) hm
    exact hz.trans (principalCocone_lift_read f x s z).symm

#print axioms localizeAlong_read
#print axioms localizeAlong_square
#print axioms principalLocalization_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
