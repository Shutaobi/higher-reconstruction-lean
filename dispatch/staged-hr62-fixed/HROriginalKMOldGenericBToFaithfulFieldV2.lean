import HROriginalKMOldGenericVFieldWitness
import HROriginalKMOldGenericBRead

/-! A faithful field reading of the actual old Wire lifts through
the literal D(B). The lifted map is injective by clearing precisely
a power of the same original denominator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalFirstVWireSide
universe u
variable (K : Type u) [Field K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

include hf in
theorem originalOldWireBToFaithfulField_unit : IsUnit (f (originalVWireSide K).b) :=
  isUnit_iff_ne_zero.mpr (fun h => originalOldWireB_not_zero K (hf (h.trans (f.map_zero).symm)))

def originalOldWireBToFaithfulField : OriginalOldWireB K →+* F :=
  IsLocalization.Away.lift (S := OriginalOldWireB K) (g := f)
    (originalVWireSide K).b (originalOldWireBToFaithfulField_unit K f hf)

theorem originalOldWireBToFaithfulField_base (a : HROriginalWireBase.Surface K) :
    originalOldWireBToFaithfulField K f hf
      (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K) a) = f a :=
  IsLocalization.Away.lift_eq (S := OriginalOldWireB K) (g := f)
    (originalVWireSide K).b (originalOldWireBToFaithfulField_unit K f hf) a

theorem originalOldWireBToFaithfulField_injective :
    Function.Injective (originalOldWireBToFaithfulField K f hf) := by
  intro x y hxy
  let g := originalOldWireBToFaithfulField K f hf
  change g x = g y at hxy
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := OriginalOldWireB K) (originalVWireSide K).b (x - y)
  have h := congrArg g ha
  change g ((x - y) * (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K)
    (originalVWireSide K).b) ^ n) =
    g (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K) a) at h
  rw [map_mul, map_sub, hxy, sub_self, zero_mul] at h
  change 0 = originalOldWireBToFaithfulField K f hf
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K) a) at h
  rw [originalOldWireBToFaithfulField_base] at h
  have hzero : a = 0 := hf (h.symm.trans (f.map_zero).symm)
  rw [hzero, map_zero] at ha
  have hu := IsLocalization.Away.algebraMap_pow_isUnit
    (S := OriginalOldWireB K) (originalVWireSide K).b n
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp ha)

#print axioms originalOldWireBToFaithfulField_base
#print axioms originalOldWireBToFaithfulField_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
