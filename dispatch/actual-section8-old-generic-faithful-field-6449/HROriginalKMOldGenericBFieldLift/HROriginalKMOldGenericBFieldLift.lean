import HROriginalKMOldGenericVFieldWitness
import HROriginalKMOldGenericBRead

/-! The same field point lifts to the literal original Wire D(B).
Its old V evaluation is determined by the original side pushout,
so X′ cannot vanish on this lift. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open W4Universal WireSideBaseChange HROriginalFirstVWireSide HROriginalFirstVOffPrincipal
open HROriginalFirstWireOffSidePushout HROriginalWireBase HROriginalResidualOffWireReads
universe u
variable (K : Type u) [Field K]

theorem originalOldGenericWirePoint_B_unit : IsUnit (originalOldGenericWirePoint K (originalVWireSide K).b) := by
  rw [originalOldGenericWirePoint_B]
  exact isUnit_one.neg

def originalOldGenericWireBPoint : OriginalOldWireB K →+* K :=
  IsLocalization.Away.lift (S := OriginalOldWireB K) (g := originalOldGenericWirePoint K)
    (originalVWireSide K).b (originalOldGenericWirePoint_B_unit K)

theorem originalOldGenericWireBPoint_base (a : HROriginalWireBase.Surface K) :
    originalOldGenericWireBPoint K (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K) a) =
      originalOldGenericWirePoint K a :=
  IsLocalization.Away.lift_eq (S := OriginalOldWireB K) (g := originalOldGenericWirePoint K)
    (originalVWireSide K).b (originalOldGenericWirePoint_B_unit K) a

theorem originalOldGenericWireBPoint_original_v (x : OldVChart K) :
    originalOldGenericWireBPoint K (originalOldWireBRead K x) = originalOldGenericVPoint K x := by
  let d := originalVWireSide K
  let e := originalVWirePresentation K
  let t := actualFirstVCutEquiv K
  let evalV : Chart d →+* K :=
    ((originalOldGenericVPoint K).comp t.toRingHom).comp e.symm.toRingHom
  let a := CommRingCat.ofHom evalV
  let b := CommRingCat.ofHom (originalOldGenericWireBPoint K)
  have com : CommRingCat.ofHom (sideBase d) ≫ a =
      CommRingCat.ofHom (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K)) ≫ b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change originalOldGenericVPoint K (t (e.symm (sideBase d z))) =
      originalOldGenericWireBPoint K (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K) z)
    have h : e (vRead K z) = sideBase d z :=
      DFunLike.congr_fun (originalVWirePresentation_wire K) z
    rw [originalOldGenericWireBPoint_base, ← h, RingEquiv.symm_apply_apply]
    rfl
  let h := sideIntoAwayB_isPushout d (originalFirstWire_relation K)
  have hr : h.desc a b com = b := by simpa only [Category.id_comp] using h.inr_desc a b com
  have hl := h.inl_desc a b com
  rw [hr] at hl
  have hz := DFunLike.congr_fun (congrArg (fun m => m.hom) hl) (e (t.symm x))
  change originalOldGenericWireBPoint K (originalOldWireBRead K x) =
    originalOldGenericVPoint K (t (e.symm (e (t.symm x)))) at hz
  rw [RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply] at hz
  exact hz

#print axioms originalOldGenericWireBPoint_base
#print axioms originalOldGenericWireBPoint_original_v
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
