import HROriginalKMOldGenericBXRead
import HROriginalKMOldGenericBFieldLift
import HROriginalKMOldGenericBToFaithfulField

/-! The second denominator is nonzero by the exact old V field
witness. Any faithful field reading of the literal old Wire
therefore factors through the displayed double principal open. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open W4Universal HROriginalFirstVWireSide HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalOldWireBXDen_ne_zero : originalOldWireBXDen K ≠ 0 := by
  intro h
  have hx := originalOldGenericWireBPoint_original_v K (oldVX K)
  change originalOldGenericWireBPoint K (originalOldWireBXDen K) =
    originalOldGenericVPoint K (oldVX K) at hx
  rw [h, map_zero] at hx
  exact originalOldGenericVPoint_X_ne_zero K hx.symm

variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

theorem originalOldWireBXToFaithfulField_unit :
    IsUnit (originalOldWireBToFaithfulField K f hf (originalOldWireBXDen K)) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply originalOldWireBXDen_ne_zero K
  apply originalOldWireBToFaithfulField_injective K f hf
  exact h.trans ((originalOldWireBToFaithfulField K f hf).map_zero).symm

def originalOldWireBXToFaithfulField : OriginalOldWireBX K →+* F :=
  IsLocalization.Away.lift (S := OriginalOldWireBX K) (g := originalOldWireBToFaithfulField K f hf)
    (originalOldWireBXDen K) (originalOldWireBXToFaithfulField_unit K f hf)

theorem originalOldWireBXToFaithfulField_base (a : OriginalOldWireB K) :
    originalOldWireBXToFaithfulField K f hf (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K) a) =
      originalOldWireBToFaithfulField K f hf a :=
  IsLocalization.Away.lift_eq (S := OriginalOldWireBX K) (g := originalOldWireBToFaithfulField K f hf)
    (originalOldWireBXDen K) (originalOldWireBXToFaithfulField_unit K f hf) a

theorem originalOldWireBXToFaithfulField_wire :
    ((originalOldWireBXToFaithfulField K f hf).comp
      (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K))).comp
      (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K)) = f := by
  apply RingHom.ext
  intro a
  change originalOldWireBXToFaithfulField K f hf (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K)
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K) a)) = f a
  rw [originalOldWireBXToFaithfulField_base, originalOldWireBToFaithfulField_base]

#print axioms originalOldWireBXDen_ne_zero
#print axioms originalOldWireBXToFaithfulField_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
