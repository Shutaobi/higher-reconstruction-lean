import D5GeoKMNamedPrincipalLocalizationPushout
import D5GeoKMNamedNativePivot34OverlapSpecialization
import D5GeoKMUniversalResidualNativeCategoricalPushout

/-! These are the exact base-change pushouts of both marked A3/A4
overlaps over the literal OldVChart → VChart map. First paste the native
chart pushout with the corresponding principal-localization pushout;
then move its output along the already-checked named q₃/p₄ isomorphism.
This is not a comparison to an uncompleted arc, nor a claim of flatness. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual W4NativeSpecialization NamedPrincipalBaseChange
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34PushoutThirdNativeAction :
    DistribMulAction (NativePivotAt c i (2 : Fin 5)) (NativePivotAt c i (2 : Fin 5)) :=
  (@Semiring.toModule (NativePivotAt c i (2 : Fin 5))
    (Ideal.Quotient.semiring (nativePivotAtIdeal c i 2))).toDistribMulAction
local instance namedA34PushoutFourthNativeAction :
    DistribMulAction (NativePivotAt c i (3 : Fin 5)) (NativePivotAt c i (3 : Fin 5)) :=
  (@Semiring.toModule (NativePivotAt c i (3 : Fin 5))
    (Ideal.Quotient.semiring (nativePivotAtIdeal c i 3))).toDistribMulAction
local instance namedA34PushoutThirdTargetAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34PushoutFourthTargetAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

theorem nativeA34ThirdPrincipal_isPushout :
    IsPushout (CommRingCat.ofHom (openSwitchedPivot K 2 NamedNativeA34Slots))
      (CommRingCat.ofHom (residualNative c i 2))
      (CommRingCat.ofHom (universalA34ThirdToNativeOpen c i))
      (CommRingCat.ofHom (nativeNamedA34ThirdOpenRead c i)) :=
  principalLocalization_isPushout (residualNative c i 2) (pivotSwitchDenominator K 2 NamedNativeA34Slots)

theorem nativeA34FourthPrincipal_isPushout :
    IsPushout (CommRingCat.ofHom (openSwitchedPivot K 3 NamedNativeA34Slots))
      (CommRingCat.ofHom (residualNative c i 3))
      (CommRingCat.ofHom (universalA34FourthToNativeOpen c i))
      (CommRingCat.ofHom (nativeNamedA34FourthOpenRead c i)) :=
  principalLocalization_isPushout (residualNative c i 3) (pivotSwitchDenominator K 3 NamedNativeA34Slots)

private theorem nativeA34ThirdBaseChange :
    IsPushout (CommRingCat.ofHom (universalSwitchedOldBase K 2 NamedNativeA34Slots))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (universalA34ThirdToNativeOpen c i))
      (CommRingCat.ofHom ((nativeNamedA34ThirdOpenRead c i).comp (nativeAtCoeff c i 2))) :=
  (nativeAtIsPushoutCommRingCat c i (2 : Fin 5)).paste_horiz (nativeA34ThirdPrincipal_isPushout c i)

private theorem nativeA34FourthBaseChange :
    IsPushout (CommRingCat.ofHom (universalSwitchedOldBase K 3 NamedNativeA34Slots))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (universalA34FourthToNativeOpen c i))
      (CommRingCat.ofHom ((nativeNamedA34FourthOpenRead c i).comp (nativeAtCoeff c i 3))) :=
  (nativeAtIsPushoutCommRingCat c i (3 : Fin 5)).paste_horiz (nativeA34FourthPrincipal_isPushout c i)

theorem namedA34ThirdBaseChange_isPushout :
    IsPushout (CommRingCat.ofHom (universalSwitchedOldBase K 2 NamedNativeA34Slots))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (namedA34SpecializeThird c i))
      (CommRingCat.ofHom (two34Coeff c i)) := by
  refine (nativeA34ThirdBaseChange c i).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (nativeNamedA34ThirdOpenEquiv c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (nativeNamedA34ThirdOpenEquiv_read c i (nativeAtCoeff c i 2 a)).trans
      (congrArg (two34Open c i) (nativeThirdNamedEquiv_C c i a))

theorem namedA34FourthBaseChange_isPushout :
    IsPushout (CommRingCat.ofHom (universalSwitchedOldBase K 3 NamedNativeA34Slots))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (namedA34SpecializeFourth c i))
      (CommRingCat.ofHom (three34Coeff c i)) := by
  refine (nativeA34FourthBaseChange c i).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (nativeNamedA34FourthOpenEquiv c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (nativeNamedA34FourthOpenEquiv_read c i (nativeAtCoeff c i 3 a)).trans
      (congrArg (three34Open c i) (nativeFourthNamedEquiv_C c i a))

#print axioms nativeA34ThirdPrincipal_isPushout
#print axioms nativeA34FourthPrincipal_isPushout
#print axioms namedA34ThirdBaseChange_isPushout
#print axioms namedA34FourthBaseChange_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
