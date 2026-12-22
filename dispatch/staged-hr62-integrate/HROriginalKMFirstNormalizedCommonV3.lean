import HROriginalKMFirstConcreteVPu
import HROriginalKMTwoAway
import D5GeoKMUniversalFirstFullWireNormalizedPv
import D5GeoKMUniversalSixthActualOldVDoubleOverlapBase

/-!
# Identify the actual v/Pu intersection with the original normalized D(U·Pv)

The old normalized ring inverts Pv and then U. The actual open in the
already glued first scheme inverts U and then the original Pv read on that
chart. The order is exchanged by the explicit localization universal
property, after the same first-wire normalization and the marked Pv read.
-/

open AlgebraicGeometry CategoryTheory

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open W4Universal HROriginalFirstWire
open HigherReconstruction.D5Contact.HROriginalKMTwoAway

universe u

noncomputable section

variable (K : Type u) [Field K]

private theorem pvTransport :
    (Submonoid.powers (pvInFullV K)).map (fullFirstVCutLocalizedEquiv K).toMonoidHom =
      Submonoid.powers (algebraMap (OldVChart K) (FullFirstOldVReciprocal K) (oldVProduct K)) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (fullFirstVCutLocalizedEquiv_Pv K)

def concreteNormalized : ConcreteVPu K ≃+* Twice (originalOldVU K) (oldVProduct K) :=
  IsLocalization.ringEquivOfRingEquiv (ConcreteVPu K) (Twice (originalOldVU K) (oldVProduct K))
    (fullFirstVCutLocalizedEquiv K) (pvTransport K)

private theorem concreteNormalized_read (x : FullFirstVReciprocal K) :
    concreteNormalized K (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K) x) =
      algebraMap (FullFirstOldVReciprocal K) (Twice (originalOldVU K) (oldVProduct K))
        (fullFirstVCutLocalizedEquiv K x) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := ConcreteVPu K)
    (Q := Twice (originalOldVU K) (oldVProduct K)) (pvTransport K) x

def concreteToOldVDenseU : ConcreteVPu K ≃+* OldVDenseU K :=
  (concreteNormalized K).trans (swap (originalOldVU K) (oldVProduct K))

theorem concreteToOldVDenseU_read (x : FirstVProductCut K) :
    concreteToOldVDenseU K (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K) (fullFirstVRead K x)) =
      exactOldVDenseURead K (oldVOpen K (actualFirstVCutEquiv K x)) := by
  change swap (originalOldVU K) (oldVProduct K)
      (concreteNormalized K (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K) (fullFirstVRead K x))) = _
  rw [concreteNormalized_read, fullFirstVCutLocalizedEquiv_read]
  exact swap_read _ _ (actualFirstVCutEquiv K x)

def oldVDenseUToConcrete : Spec (.of (OldVDenseU K)) ≅ Spec (.of (ConcreteVPu K)) where
  hom := Spec.map (concreteToOldVDenseU K).toCommRingCatIso.hom
  inv := Spec.map (concreteToOldVDenseU K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def oldVDenseUToOriginalCommon : Spec (.of (OldVDenseU K)) ≅ commonVPu K :=
  oldVDenseUToConcrete K ≪≫ concreteVPuIso K

def oldVDenseUToVWire : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (FirstVProductCut K)) :=
  Spec.map (CommRingCat.ofHom (((exactOldVDenseURead K).comp (oldVOpen K)).comp
    (actualFirstVCutEquiv K).toRingHom))

theorem oldVDenseUToOriginalCommon_reads_v :
    (oldVDenseUToOriginalCommon K).hom ≫ commonVPuToV K = oldVDenseUToVWire K := by
  have hp : (CommRingCat.ofHom (fullFirstVRead K) ≫
      CommRingCat.ofHom (algebraMap (FullFirstVReciprocal K) (ConcreteVPu K))) ≫
      (concreteToOldVDenseU K).toCommRingCatIso.hom =
      CommRingCat.ofHom (((exactOldVDenseURead K).comp (oldVOpen K)).comp
        (actualFirstVCutEquiv K).toRingHom) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact concreteToOldVDenseU_read K x
  change ((oldVDenseUToConcrete K).hom ≫ (concreteVPuIso K).hom) ≫ commonVPuToV K = _
  rw [Category.assoc, concreteVPu_to_original_v]
  simp only [oldVDenseUToConcrete, pvOpenInFullV, vLeg, oldVDenseUToVWire, ← Spec.map_comp, hp]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

#print axioms concreteToOldVDenseU_read
#print axioms oldVDenseUToOriginalCommon
#print axioms oldVDenseUToOriginalCommon_reads_v
