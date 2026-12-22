import HROriginalKMSecondVAtlasPairs
import D5GeoKMNamedNativePivot34OverlapTransitionAtoms

/-! The fixed adjacent slot set used by the original A₃/A₄ ring
isomorphism is exactly the slot set of the existing universal five/six
atlas in both directions. Reindex by the canonical localization
arrows and compare by the already established faithful common read. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasReindex

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondPivotLargeSquare
open HROriginalSecondPivotMinDense HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K]

private theorem band34 : slotBand (2 : Fin 5) 3 = NamedNativeA34Slots :=
  slotBand_of_le 2 3 (by decide)

private theorem band43 : slotBand (3 : Fin 5) 2 = NamedNativeA34Slots :=
  (slotBand_symm 3 2).trans band34

def namedA34ThirdAtlasRead : SwitchedPivot K 2 (slotBand 2 3) →+* UniversalNamedA34ThirdOpen K :=
  replaceSlotOpen K 2 (slotBand 2 3) NamedNativeA34Slots (le_of_eq band34)

def namedA34FourthAtlasRead : SwitchedPivot K 3 (slotBand 3 2) →+* UniversalNamedA34FourthOpen K :=
  replaceSlotOpen K 3 (slotBand 3 2) NamedNativeA34Slots (le_of_eq band43)

theorem namedA34ThirdAtlasRead_open :
    (namedA34ThirdAtlasRead K).comp (openSwitchedPivot K 2 (slotBand 2 3)) =
      openSwitchedPivot K 2 NamedNativeA34Slots :=
  RingHom.ext (replaceSlotOpen_read K 2 (slotBand 2 3) NamedNativeA34Slots (le_of_eq band34))

theorem namedA34FourthAtlasRead_open :
    (namedA34FourthAtlasRead K).comp (openSwitchedPivot K 3 (slotBand 3 2)) =
      openSwitchedPivot K 3 NamedNativeA34Slots :=
  RingHom.ext (replaceSlotOpen_read K 3 (slotBand 3 2) NamedNativeA34Slots (le_of_eq band43))

variable [CharZero K]

private theorem namedA34UniversalTransition_dense (x : UniversalNamedA34ThirdOpen K) :
    localizedResidualSigma K 3 NamedNativeA34Slots (universalNamedA34Transition K x) =
      localizedResidualSigma K 2 NamedNativeA34Slots x :=
  originalMinTransition_dense K 2 3 (by decide) x

private theorem namedA34UniversalTransition_symm_dense (x : UniversalNamedA34FourthOpen K) :
    localizedResidualSigma K 2 NamedNativeA34Slots ((universalNamedA34Transition K).symm x) =
      localizedResidualSigma K 3 NamedNativeA34Slots x := by
  have h := namedA34UniversalTransition_dense K ((universalNamedA34Transition K).symm x)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

theorem namedA34AtlasTransition43 :
    (namedA34FourthAtlasRead K).comp (vAtlasTRing K 3 2) =
      (universalNamedA34Transition K).toRingHom.comp (namedA34ThirdAtlasRead K) := by
  apply RingHom.ext
  intro x
  apply localizedResidualSigma_injective K 3 NamedNativeA34Slots
  change localizedResidualSigma K 3 NamedNativeA34Slots
      (namedA34FourthAtlasRead K (vAtlasTRing K 3 2 x)) =
    localizedResidualSigma K 3 NamedNativeA34Slots
      (universalNamedA34Transition K (namedA34ThirdAtlasRead K x))
  calc
    _ = localizedResidualSigma K 3 (slotBand 3 2) (vAtlasTRing K 3 2 x) :=
      DFunLike.congr_fun (pivotRestriction_dense K 3 (slotBand 3 2) NamedNativeA34Slots (le_of_eq band43)) _
    _ = localizedResidualSigma K 2 (slotBand 2 3) x :=
      vAtlasTRing_dense K 3 2 x
    _ = localizedResidualSigma K 2 NamedNativeA34Slots (namedA34ThirdAtlasRead K x) :=
      (DFunLike.congr_fun (pivotRestriction_dense K 2 (slotBand 2 3) NamedNativeA34Slots (le_of_eq band34)) x).symm
    _ = _ := (namedA34UniversalTransition_dense K _).symm

theorem namedA34AtlasTransition34 :
    (namedA34ThirdAtlasRead K).comp (vAtlasTRing K 2 3) =
      (universalNamedA34Transition K).symm.toRingHom.comp (namedA34FourthAtlasRead K) := by
  apply RingHom.ext
  intro x
  apply localizedResidualSigma_injective K 2 NamedNativeA34Slots
  change localizedResidualSigma K 2 NamedNativeA34Slots
      (namedA34ThirdAtlasRead K (vAtlasTRing K 2 3 x)) =
    localizedResidualSigma K 2 NamedNativeA34Slots
      ((universalNamedA34Transition K).symm (namedA34FourthAtlasRead K x))
  calc
    _ = localizedResidualSigma K 2 (slotBand 2 3) (vAtlasTRing K 2 3 x) :=
      DFunLike.congr_fun (pivotRestriction_dense K 2 (slotBand 2 3) NamedNativeA34Slots (le_of_eq band34)) _
    _ = localizedResidualSigma K 3 (slotBand 3 2) x :=
      vAtlasTRing_dense K 2 3 x
    _ = localizedResidualSigma K 3 NamedNativeA34Slots (namedA34FourthAtlasRead K x) :=
      (DFunLike.congr_fun (pivotRestriction_dense K 3 (slotBand 3 2) NamedNativeA34Slots (le_of_eq band43)) x).symm
    _ = _ := (namedA34UniversalTransition_symm_dense K _).symm

#print axioms namedA34ThirdAtlasRead_open
#print axioms namedA34FourthAtlasRead_open
#print axioms namedA34AtlasTransition43
#print axioms namedA34AtlasTransition34

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasReindex
