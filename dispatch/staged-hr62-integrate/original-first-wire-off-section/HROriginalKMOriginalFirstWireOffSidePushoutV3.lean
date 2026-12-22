import HROriginalKMOriginalFirstWireOffChartIso
import Mathlib.RingTheory.Localization.Away.Basic

/-! When B or C is inverted, the actual base change of the first
side chart is the principal open of the original surface itself.
The pushout identifies the original coefficient ring and the actual
chart map, not a different open in the dense chart. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.HROriginalFirstWireOffSidePushout

open WireSideBaseChange HROriginalFirstWireOffChartIso
universe u
variable {R : Type u} [CommRing R]
variable (d : Side R) (h : d.a * d.c + d.b * d.e = 0)

private theorem side_relation_after {S : Type u} [CommRing S] (f : R →+* S)
    (hr : d.a * d.c + d.b * d.e = 0) :
    (mapSide d f).a * (mapSide d f).c + (mapSide d f).b * (mapSide d f).e = 0 := by
  change f d.a * f d.c + f d.b * f d.e = 0
  rw [← map_mul, ← map_mul, ← map_add, hr, map_zero]

local notation "bRead" => algebraMap R (Localization.Away d.b)
local notation "cRead" => algebraMap R (Localization.Away d.c)

private def awayBEquiv : Chart (mapSide d bRead) ≃+* Localization.Away d.b :=
  sideChartIsoAtUnitB (mapSide d bRead)
    (IsLocalization.Away.invSelf (S := Localization.Away d.b) d.b)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away d.b) d.b)
    (side_relation_after d bRead h)

private def awayCEquiv : Chart (mapSide d cRead) ≃+* Localization.Away d.c :=
  sideChartIsoAtUnitC (mapSide d cRead)
    (IsLocalization.Away.invSelf (S := Localization.Away d.c) d.c)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away d.c) d.c)
    (side_relation_after d cRead h)

def sideIntoAwayB : Chart d →+* Localization.Away d.b :=
  (awayBEquiv d h).toRingHom.comp (sideChange d bRead)

def sideIntoAwayC : Chart d →+* Localization.Away d.c :=
  (awayCEquiv d h).toRingHom.comp (sideChange d cRead)

theorem sideIntoAwayB_isPushout :
    IsPushout (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom bRead)
      (CommRingCat.ofHom (sideIntoAwayB d h)) (𝟙 _) := by
  refine (sideChange_isPushout d bRead).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (awayBEquiv d h).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    exact sideChartIsoAtUnitB_coeff (mapSide d bRead)
      (IsLocalization.Away.invSelf (S := Localization.Away d.b) d.b)
      (IsLocalization.Away.mul_invSelf (S := Localization.Away d.b) d.b)
      (side_relation_after d bRead h)

theorem sideIntoAwayC_isPushout :
    IsPushout (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom cRead)
      (CommRingCat.ofHom (sideIntoAwayC d h)) (𝟙 _) := by
  refine (sideChange_isPushout d cRead).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (awayCEquiv d h).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    exact sideChartIsoAtUnitC_coeff (mapSide d cRead)
      (IsLocalization.Away.invSelf (S := Localization.Away d.c) d.c)
      (IsLocalization.Away.mul_invSelf (S := Localization.Away d.c) d.c)
      (side_relation_after d cRead h)

#print axioms sideIntoAwayB_isPushout
#print axioms sideIntoAwayC_isPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.HROriginalFirstWireOffSidePushout
