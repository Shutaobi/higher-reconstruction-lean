import HROriginalKMOriginalFirstWireOffVGlobal
import HROriginalKMOriginalSecondOffEight

/-! The literal old V chart is read over D(B) by the exact 3058
ring map, conjugated using the independently checked old V chart
equivalence. This is the map through the same first wire arrow,
not an affine arc specialization. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open W4Universal HROriginalFirstVWireSide HROriginalFirstVOffPrincipal HROriginalFirstWireOffVGlobal
open HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondToFirst HROriginalSecondOffEight
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

abbrev OriginalOldWireB := Localization.Away (originalVWireSide K).b

def originalOldWireBRead : OldVChart K →+* OriginalOldWireB K :=
  (originalVOpenBRead K).comp (actualFirstVCutEquiv K).symm.toRingHom

theorem originalOldWireBRead_v_cut :
    (originalOldWireBRead K).comp (actualFirstVCutEquiv K).toRingHom = originalVOpenBRead K := by
  apply RingHom.ext
  intro x
  change originalVOpenBRead K ((actualFirstVCutEquiv K).symm (actualFirstVCutEquiv K x)) =
    originalVOpenBRead K x
  rw [RingEquiv.symm_apply_apply]

theorem originalOldWireBRead_to_first :
    exactSpecMap (originalOldWireBRead K) ≫ originalOldVIntoFirst K = originalFirstWireOnB K := by
  have hi : (oldVCutIso K).hom = exactSpecMap (actualFirstVCutEquiv K).toRingHom := rfl
  let a : CommRingCat.of (OldVChart K) ⟶ CommRingCat.of (OriginalOldWireB K) :=
    CommRingCat.ofHom (originalOldWireBRead K)
  let b : CommRingCat.of (FirstVProductCut K) ⟶ CommRingCat.of (OldVChart K) :=
    CommRingCat.ofHom (actualFirstVCutEquiv K).toRingHom
  have hc : exactSpecMap (originalOldWireBRead K) ≫ exactSpecMap (actualFirstVCutEquiv K).toRingHom =
      exactSpecMap (R := FirstVProductCut K) (S := OriginalOldWireB K)
        ((originalOldWireBRead K).comp (actualFirstVCutEquiv K).toRingHom) := by
    change Spec.map a ≫ Spec.map b = Spec.map (b ≫ a)
    exact (Spec.map_comp b a).symm
  rw [originalOldVIntoFirst, ← Category.assoc, hi, hc, originalOldWireBRead_v_cut, originalFirstWireOnB]

#print axioms originalOldWireBRead_v_cut
#print axioms originalOldWireBRead_to_first
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
