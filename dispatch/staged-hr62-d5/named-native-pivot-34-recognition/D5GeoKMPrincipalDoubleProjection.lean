import HROriginalKMTwoAway
import D5GeoKMNamedPrincipalLocalizationPushout

/-! Comparing ordered projections into a shared double principal open.
The one-step map from the first principal ring into the reverse-order
presentation is the canonical localization map, not just equal on a
chosen dense subring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.HROriginalKMTwoAway
universe u
variable {R : Type u} [CommRing R] (a b : R)

def principalToSwappedDouble : Localization.Away a →+* Twice b a :=
  localizeAlong (algebraMap R (Localization.Away b)) a

theorem principalToSwappedDouble_read (z : R) :
    principalToSwappedDouble a b (algebraMap R (Localization.Away a) z) = base b a z :=
  localizeAlong_read (algebraMap R (Localization.Away b)) a z

theorem principalToSwappedDouble_ordered :
    (swap a b).toRingHom.comp (algebraMap (Localization.Away a) (Twice a b)) =
      principalToSwappedDouble a b := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  intro z
  change swap a b (base a b z) =
    principalToSwappedDouble a b (algebraMap R (Localization.Away a) z)
  exact (swap_read a b z).trans (principalToSwappedDouble_read a b z).symm

theorem principalToSwappedDouble_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
      (CommRingCat.ofHom (algebraMap R (Localization.Away b)))
      (CommRingCat.ofHom (principalToSwappedDouble a b))
      (CommRingCat.ofHom (algebraMap (Localization.Away b) (Twice b a))) :=
  principalLocalization_isPushout (algebraMap R (Localization.Away b)) a

#print axioms principalToSwappedDouble_read
#print axioms principalToSwappedDouble_ordered
#print axioms principalToSwappedDouble_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
