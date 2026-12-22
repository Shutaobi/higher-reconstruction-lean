import D5GeoKMNamedPrincipalLocalizationPushout

/-! Principal base change to an independently named target mark y.
The equality f(x)=y is used to prove the unit and abstractly to
transport the pushout; no specialized type cast is needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
open CategoryTheory CategoryTheory.Limits
universe u
variable {A N : Type u} [CommRing A] [CommRing N]
variable (f : A →+* N) (x : A) (y : N)

private theorem localizeMatching_unit (h : f x = y) :
    IsUnit (((algebraMap N (Localization.Away y)).comp f) x) := by
  change IsUnit (algebraMap N (Localization.Away y) (f x))
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y

def localizeToMatching (h : f x = y) : Localization.Away x →+* Localization.Away y :=
  IsLocalization.Away.lift (S := Localization.Away x) (g := (algebraMap N (Localization.Away y)).comp f)
    x (localizeMatching_unit f x y h)

variable (h : f x = y)

theorem localizeToMatching_read (z : A) :
    localizeToMatching f x y h (algebraMap A (Localization.Away x) z) =
      algebraMap N (Localization.Away y) (f z) :=
  IsLocalization.Away.lift_eq (S := Localization.Away x) (g := (algebraMap N (Localization.Away y)).comp f)
    x (localizeMatching_unit f x y h) z

theorem localizeToMatching_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap A (Localization.Away x))) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (localizeToMatching f x y h))
      (CommRingCat.ofHom (algebraMap N (Localization.Away y))) := by
  subst y
  have ht : localizeToMatching f x (f x) rfl = localizeAlong f x := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro z
    exact (localizeToMatching_read f x (f x) rfl z).trans (localizeAlong_read f x z).symm
  rw [ht]
  exact principalLocalization_isPushout f x

#print axioms localizeToMatching_read
#print axioms localizeToMatching_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
