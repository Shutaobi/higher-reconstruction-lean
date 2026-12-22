import HROriginalKMTwoAway

/-! A specified equivalence of the first localization transports the
second localization at its specified image. Both open orders retain the
same map from the entire original ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalKMAwayPresentation

universe u v

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

private theorem symmDen (e : A ≃+* B) (a : A) (b : B) (h : e a = b) : e.symm b = a :=
  (congrArg e.symm h).symm.trans (e.symm_apply_apply a)

private theorem readUnit (e : A ≃+* B) (a : A) (b : B) (h : e a = b) :
    IsUnit ((algebraMap B (Localization.Away b)).comp e.toRingHom a) := by
  change IsUnit (algebraMap B (Localization.Away b) (e a))
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b

private def transportAwayHom (e : A ≃+* B) (a : A) (b : B) (h : e a = b) :
    Localization.Away a →+* Localization.Away b :=
  IsLocalization.Away.lift (S := Localization.Away a) (g := (algebraMap B (Localization.Away b)).comp e.toRingHom)
    a (readUnit e a b h)

private theorem transportAwayHom_read (e : A ≃+* B) (a : A) (b : B) (h : e a = b) (x : A) :
    transportAwayHom e a b h (algebraMap A (Localization.Away a) x) =
      algebraMap B (Localization.Away b) (e x) :=
  IsLocalization.Away.lift_eq (S := Localization.Away a)
    (g := (algebraMap B (Localization.Away b)).comp e.toRingHom) a (readUnit e a b h) x

private theorem transportAwayHom_roundtrip (e : A ≃+* B) (a : A) (b : B) (h : e a = b) :
    (transportAwayHom e.symm b a (symmDen e a b h)).comp (transportAwayHom e a b h) =
      RingHom.id (Localization.Away a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  intro x
  change transportAwayHom e.symm b a (symmDen e a b h)
      (transportAwayHom e a b h (algebraMap A (Localization.Away a) x)) =
    algebraMap A (Localization.Away a) x
  simp only [transportAwayHom_read, RingEquiv.symm_apply_apply]

def transportAway (e : A ≃+* B) (a : A) (b : B) (h : e a = b) :
    Localization.Away a ≃+* Localization.Away b :=
  RingEquiv.ofRingHom (transportAwayHom e a b h) (transportAwayHom e.symm b a (symmDen e a b h))
    (transportAwayHom_roundtrip e.symm b a (symmDen e a b h)) (transportAwayHom_roundtrip e a b h)

theorem transportAway_read (e : A ≃+* B) (a : A) (b : B) (h : e a = b) (x : A) :
    transportAway e a b h (algebraMap A (Localization.Away a) x) = algebraMap B (Localization.Away b) (e x) :=
  transportAwayHom_read e a b h x

def multiplyAwayPresentation (a b : A) (e : Localization.Away a ≃+* B) (q : B)
    (h : e (algebraMap A (Localization.Away a) b) = q) :
    HROriginalKMTwoAway.Twice b a ≃+* Localization.Away q :=
  (HROriginalKMTwoAway.swap b a).trans (transportAway e (algebraMap A (Localization.Away a) b) q h)

theorem multiplyAwayPresentation_read (a b : A) (e : Localization.Away a ≃+* B)
    (q : B) (h : e (algebraMap A (Localization.Away a) b) = q) (x : A) :
    multiplyAwayPresentation a b e q h (HROriginalKMTwoAway.base b a x) =
      algebraMap B (Localization.Away q) (e (algebraMap A (Localization.Away a) x)) := by
  rw [multiplyAwayPresentation, RingEquiv.trans_apply, HROriginalKMTwoAway.swap_read]
  exact transportAway_read e (algebraMap A (Localization.Away a) b) q h (algebraMap A (Localization.Away a) x)

#print axioms transportAway_read
#print axioms multiplyAwayPresentation_read

end HigherReconstruction.D5Contact.HROriginalKMAwayPresentation
