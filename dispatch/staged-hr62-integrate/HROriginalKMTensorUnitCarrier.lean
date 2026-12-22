import HROriginalKMTensorUnitTarget

/-! Expose the generic tensor carrier and its commutative-ring
dictionary as reducible named terms for difficult actual targets.
Do not ask concrete typeclass synthesis to rediscover this dictionary. -/
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUnitCarrier

open HROriginalKMTensorUniversalTools HROriginalKMTensorUnitTarget
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

abbrev unitTargetCarrier : Type u := S ⊗[R] R

def unitTargetCarrierRing : CommRing (unitTargetCarrier R S) :=
  inferInstanceAs (CommRing (S ⊗[R] R))

def unitTargetFromBase : S →+* unitTargetCarrier R S := tensorLeftRing R S R

def unitTargetFromOld : R →+* unitTargetCarrier R S := tensorRightRing R S R

theorem unitTargetEquiv_reads_base (s : S) :
    tensorUnitTargetEquiv R S (unitTargetFromBase R S s) = s :=
  tensorUnitToBase_reads_left R S s

theorem unitTargetEquiv_reads_old (r : R) :
    tensorUnitTargetEquiv R S (unitTargetFromOld R S r) = algebraMap R S r :=
  tensorUnitToBase_reads_right R S r

#print axioms unitTargetEquiv_reads_base
#print axioms unitTargetEquiv_reads_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUnitCarrier
