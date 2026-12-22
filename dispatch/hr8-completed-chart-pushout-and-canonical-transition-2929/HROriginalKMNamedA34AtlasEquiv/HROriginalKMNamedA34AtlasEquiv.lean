import HROriginalKMNamedA34AtlasReindex

/-! The two A₃/A₄ reindexings really are isomorphisms of the literal
affine pair rings. The inverse is the reverse universal localization
map at the same finite set of switched slots, not a chosen equality
of models. Both preserve the original V coefficient maps. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasEquiv

open W4Universal UniversalResidual HROriginalSecondPivotBands HROriginalSecondPivotUnion
open HROriginalKMNamedA34AtlasReindex
universe u
variable (K : Type u) [Field K]

private theorem band34 : slotBand (2 : Fin 5) 3 = NamedNativeA34Slots :=
  slotBand_of_le 2 3 (by decide)

private theorem band43 : slotBand (3 : Fin 5) 2 = NamedNativeA34Slots :=
  (slotBand_symm 3 2).trans band34

private theorem namedA34_reindex_inverse (r : Fin 5) (J L : Finset (Fin 4))
    (h : J ⊆ L) (h' : L ⊆ J) :
    (replaceSlotOpen K r L J h').comp (replaceSlotOpen K r J L h) =
      RingHom.id (SwitchedPivot K r J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pivotSwitchDenominator K r J))
  apply RingHom.ext
  intro x
  change replaceSlotOpen K r L J h' (replaceSlotOpen K r J L h (openSwitchedPivot K r J x)) =
    openSwitchedPivot K r J x
  rw [replaceSlotOpen_read, replaceSlotOpen_read]

def namedA34ThirdAtlasEquiv : SwitchedPivot K 2 (slotBand 2 3) ≃+* UniversalNamedA34ThirdOpen K :=
  RingEquiv.ofRingHom (namedA34ThirdAtlasRead K)
    (replaceSlotOpen K 2 NamedNativeA34Slots (slotBand 2 3) (le_of_eq band34.symm))
    (namedA34_reindex_inverse K 2 NamedNativeA34Slots (slotBand 2 3)
      (le_of_eq band34.symm) (le_of_eq band34))
    (namedA34_reindex_inverse K 2 (slotBand 2 3) NamedNativeA34Slots
      (le_of_eq band34) (le_of_eq band34.symm))

def namedA34FourthAtlasEquiv : SwitchedPivot K 3 (slotBand 3 2) ≃+* UniversalNamedA34FourthOpen K :=
  RingEquiv.ofRingHom (namedA34FourthAtlasRead K)
    (replaceSlotOpen K 3 NamedNativeA34Slots (slotBand 3 2) (le_of_eq band43.symm))
    (namedA34_reindex_inverse K 3 NamedNativeA34Slots (slotBand 3 2)
      (le_of_eq band43.symm) (le_of_eq band43))
    (namedA34_reindex_inverse K 3 (slotBand 3 2) NamedNativeA34Slots
      (le_of_eq band43) (le_of_eq band43.symm))

theorem namedA34ThirdAtlasEquiv_old :
    (namedA34ThirdAtlasEquiv K).toRingHom.comp
        ((openSwitchedPivot K 2 (slotBand 2 3)).comp (oldToResidual K 2)) =
      universalSwitchedOldBase K 2 NamedNativeA34Slots := by
  change (namedA34ThirdAtlasRead K).comp
      ((openSwitchedPivot K 2 (slotBand 2 3)).comp (oldToResidual K 2)) = _
  rw [← RingHom.comp_assoc, namedA34ThirdAtlasRead_open]
  rfl

theorem namedA34FourthAtlasEquiv_old :
    (namedA34FourthAtlasEquiv K).toRingHom.comp
        ((openSwitchedPivot K 3 (slotBand 3 2)).comp (oldToResidual K 3)) =
      universalSwitchedOldBase K 3 NamedNativeA34Slots := by
  change (namedA34FourthAtlasRead K).comp
      ((openSwitchedPivot K 3 (slotBand 3 2)).comp (oldToResidual K 3)) = _
  rw [← RingHom.comp_assoc, namedA34FourthAtlasRead_open]
  rfl

#print axioms namedA34ThirdAtlasEquiv
#print axioms namedA34FourthAtlasEquiv
#print axioms namedA34ThirdAtlasEquiv_old
#print axioms namedA34FourthAtlasEquiv_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasEquiv
