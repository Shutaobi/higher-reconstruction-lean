import D5GeoKMNamedPrincipalLocalizationPushout

/-! True categorical coefficient pushout read into an explicitly
typed raw commutative target. This interface does not quantify over
a bundled target or use a cocone's dependent coercion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRawRingPushout
open CategoryTheory CategoryTheory.Limits
universe u
variable {R A B N T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing N] [CommRing T]

def originalRawRingPushoutRead
    {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
    (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom p) (CommRingCat.ofHom m))
    (a : A →+* T) (b : B →+* T) (h : a.comp f = b.comp g) : N →+* T :=
  let d : CommRingCat.of N ⟶ CommRingCat.of T :=
    P.desc (CommRingCat.ofHom a) (CommRingCat.ofHom b) (CommRingCat.hom_ext h)
  d.hom

theorem originalRawRingPushoutRead_left
    {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
    (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom p) (CommRingCat.ofHom m))
    (a : A →+* T) (b : B →+* T) (h : a.comp f = b.comp g) (x : A) :
    originalRawRingPushoutRead P a b h (p x) = a x :=
  congrArg (fun q : CommRingCat.of A ⟶ CommRingCat.of T => q.hom x)
    (P.inl_desc (CommRingCat.ofHom a) (CommRingCat.ofHom b) (CommRingCat.hom_ext h))

theorem originalRawRingPushoutRead_right
    {f : R →+* A} {g : R →+* B} {p : A →+* N} {m : B →+* N}
    (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom p) (CommRingCat.ofHom m))
    (a : A →+* T) (b : B →+* T) (h : a.comp f = b.comp g) (x : B) :
    originalRawRingPushoutRead P a b h (m x) = b x :=
  congrArg (fun q : CommRingCat.of B ⟶ CommRingCat.of T => q.hom x)
    (P.inr_desc (CommRingCat.ofHom a) (CommRingCat.ofHom b) (CommRingCat.hom_ext h))

#print axioms originalRawRingPushoutRead_left
#print axioms originalRawRingPushoutRead_right
end HigherReconstruction.D5Contact.HROriginalRawRingPushout
