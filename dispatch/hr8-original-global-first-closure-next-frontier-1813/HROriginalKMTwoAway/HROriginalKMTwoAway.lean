import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Two literal principal localizations, with readbacks from the common base

Both orders must use the same two structural elements. The two lifts below
give the equality on every element of the starting ring, not a chosen
abstract equivalence of the resulting presentations.
-/

namespace HigherReconstruction.D5Contact.HROriginalKMTwoAway

universe u

noncomputable section

variable {R : Type u} [CommRing R] (a b : R)

abbrev Twice := Localization.Away (algebraMap R (Localization.Away a) b)

def base : R →+* Twice a b :=
  (algebraMap (Localization.Away a) (Twice a b)).comp (algebraMap R (Localization.Away a))

private theorem base_first_unit : IsUnit (base a b a) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map
    (algebraMap (Localization.Away a) (Twice a b))

private theorem base_second_unit : IsUnit (base a b b) :=
  IsLocalization.Away.algebraMap_isUnit (S := Twice a b) (algebraMap R (Localization.Away a) b)

private def intermediate : Localization.Away a →+* Twice b a :=
  IsLocalization.Away.lift (S := Localization.Away a) (g := base b a) a (base_second_unit b a)

private theorem intermediate_read (x : R) :
    intermediate a b (algebraMap R (Localization.Away a) x) = base b a x :=
  IsLocalization.Away.lift_eq _ _ _

def swapHom : Twice a b →+* Twice b a :=
  IsLocalization.Away.lift (S := Twice a b) (g := intermediate a b)
    (algebraMap R (Localization.Away a) b) (by
      rw [intermediate_read]
      exact base_first_unit b a)

theorem swapHom_read (x : R) : swapHom a b (base a b x) = base b a x := by
  unfold base at *
  change swapHom a b
      (algebraMap (Localization.Away a) (Twice a b) (algebraMap R (Localization.Away a) x)) = _
  rw [swapHom, IsLocalization.Away.lift_eq, intermediate_read]

private theorem swapHom_roundtrip : (swapHom b a).comp (swapHom a b) = RingHom.id (Twice a b) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (Localization.Away a) b))
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  intro x
  change swapHom b a (swapHom a b (base a b x)) = base a b x
  rw [swapHom_read, swapHom_read]

def swap : Twice a b ≃+* Twice b a :=
  RingEquiv.ofRingHom (swapHom a b) (swapHom b a) (swapHom_roundtrip b a) (swapHom_roundtrip a b)

theorem swap_read (x : R) : swap a b (base a b x) = base b a x :=
  swapHom_read a b x

end

end HigherReconstruction.D5Contact.HROriginalKMTwoAway

open HigherReconstruction.D5Contact.HROriginalKMTwoAway

#print axioms swapHom_read
#print axioms swap
#print axioms swap_read
