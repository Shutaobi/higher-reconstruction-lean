import D5GeoKMNamedNativePivot34Recognition
import D5GeoKMUniversalResidualNativeCategoricalPushout

/-! The whole affine named A3/A4 rings, with their original marked p/q
and literal VChart coefficient maps, are the base-change pushouts of
EAt₂/EAt₃ along the given old specialization. This is distinct from
the overlap (no principal inversion), from the uncompleted arc, and
from identifying the completed old V chart itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual W4NativeSpecialization
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34WholeThirdTargetRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedA34WholeFourthTargetRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

def namedA34ChartThirdRead : EAt K (2 : Fin 5) →+* ThirdPivot c i :=
  (nativeThirdNamedEquiv c i).toRingHom.comp (residualNative c i 2)

def namedA34ChartFourthRead : EAt K (3 : Fin 5) →+* FourthPivot c i :=
  (nativeFourthNamedEquiv c i).toRingHom.comp (residualNative c i 3)

theorem namedA34ChartThirdRead_marks :
    namedA34ChartThirdRead c i (pAt K 2) = thirdPivotP c i ∧
      namedA34ChartThirdRead c i (qAt K 2) = thirdPivotQ c i := by
  constructor
  · change nativeThirdNamedEquiv c i (residualNative c i 2 (pAt K 2)) = _
    rw [residualNative_P, nativeThirdNamedEquiv_p]
  · change nativeThirdNamedEquiv c i (residualNative c i 2 (qAt K 2)) = _
    rw [residualNative_Q, nativeThirdNamedEquiv_q]

theorem namedA34ChartFourthRead_marks :
    namedA34ChartFourthRead c i (pAt K 3) = fourthPivotP c i ∧
      namedA34ChartFourthRead c i (qAt K 3) = fourthPivotQ c i := by
  constructor
  · change nativeFourthNamedEquiv c i (residualNative c i 3 (pAt K 3)) = _
    rw [residualNative_P, nativeFourthNamedEquiv_p]
  · change nativeFourthNamedEquiv c i (residualNative c i 3 (qAt K 3)) = _
    rw [residualNative_Q, nativeFourthNamedEquiv_q]

theorem namedA34ChartThird_isPushout :
    IsPushout (CommRingCat.ofHom (oldToResidual K (2 : Fin 5)))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (namedA34ChartThirdRead c i)) (CommRingCat.ofHom (thirdPivotScalar c i)) := by
  refine (nativeAtIsPushoutCommRingCat c i (2 : Fin 5)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (nativeThirdNamedEquiv c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact nativeThirdNamedEquiv_C c i a

theorem namedA34ChartFourth_isPushout :
    IsPushout (CommRingCat.ofHom (oldToResidual K (3 : Fin 5)))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (namedA34ChartFourthRead c i)) (CommRingCat.ofHom (fourthPivotScalar c i)) := by
  refine (nativeAtIsPushoutCommRingCat c i (3 : Fin 5)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (nativeFourthNamedEquiv c i).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact nativeFourthNamedEquiv_C c i a

#print axioms namedA34ChartThirdRead_marks
#print axioms namedA34ChartFourthRead_marks
#print axioms namedA34ChartThird_isPushout
#print axioms namedA34ChartFourth_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
