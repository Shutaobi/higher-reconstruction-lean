import HROriginalKMNamedA34SpecSpecialization
import HROriginalKMNativeSpecPushout
import D5GeoKMNamedNativePivot34OverlapBaseChange

/-! Genuine affine Cartesian squares at the two A₃/A₄ principal opens.
The chart square and the map to the old V coefficient chart are kept
separate. Only literal ring pushouts are used. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34SpecCartesian

open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
open HROriginalKMNamedA34SpecOpens HROriginalKMNamedA34SpecSpecialization
universe u

private theorem namedA34_transport_principal_pushout {A B E F C D : Type u}
    [CommRing A] [CommRing B] [CommRing E] [CommRing F] [CommRing C] [CommRing D]
    (l : A →+* B) (s : A →+* E) (b : B →+* F) (p : E →+* F)
    (e : E ≃+* C) (t : F ≃+* D) (q : C →+* D)
    (h : IsPushout (CommRingCat.ofHom l) (CommRingCat.ofHom s)
      (CommRingCat.ofHom b) (CommRingCat.ofHom p))
    (hq : t.toRingHom.comp p = q.comp e.toRingHom) :
    IsPushout (CommRingCat.ofHom l) (CommRingCat.ofHom (e.toRingHom.comp s))
      (CommRingCat.ofHom (t.toRingHom.comp b)) (CommRingCat.ofHom q) := by
  refine h.of_iso (Iso.refl _) (Iso.refl _) e.toCommRingCatIso t.toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp]
    rfl
  · simp only [← CommRingCat.ofHom_comp, ← hq]
    rfl

variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34CartesianThirdNativeRing : CommRing (NativePivotAt c i (2 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 2)
local instance namedA34CartesianFourthNativeRing : CommRing (NativePivotAt c i (3 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 3)
local instance namedA34CartesianThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedA34CartesianFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

theorem namedA34ThirdSpec_principal_cartesian :
    IsPullback (namedA34ThirdLeg c i) (namedA34PairThirdSpecialization c i)
      (namedA34ChartThirdSpecialization c i) (exactSpecMap (openSwitchedPivot K 2 NamedNativeA34Slots)) :=
  nativeSpec_of_ring_pushout (namedA34_transport_principal_pushout
    (openSwitchedPivot K 2 NamedNativeA34Slots) (residualNative c i 2)
    (universalA34ThirdToNativeOpen c i) (nativeNamedA34ThirdOpenRead c i)
    (nativeThirdNamedEquiv c i) (nativeNamedA34ThirdOpenEquiv c i) (two34Open c i)
    (nativeA34ThirdPrincipal_isPushout c i) (RingHom.ext (nativeNamedA34ThirdOpenEquiv_read c i)))

theorem namedA34FourthSpec_principal_cartesian :
    IsPullback (namedA34FourthLeg c i) (namedA34PairFourthSpecialization c i)
      (namedA34ChartFourthSpecialization c i) (exactSpecMap (openSwitchedPivot K 3 NamedNativeA34Slots)) :=
  nativeSpec_of_ring_pushout (namedA34_transport_principal_pushout
    (openSwitchedPivot K 3 NamedNativeA34Slots) (residualNative c i 3)
    (universalA34FourthToNativeOpen c i) (nativeNamedA34FourthOpenRead c i)
    (nativeFourthNamedEquiv c i) (nativeNamedA34FourthOpenEquiv c i) (three34Open c i)
    (nativeA34FourthPrincipal_isPushout c i) (RingHom.ext (nativeNamedA34FourthOpenEquiv_read c i)))

theorem namedA34ThirdSpec_oldV_cartesian :
    IsPullback (exactSpecMap (two34Coeff c i)) (namedA34PairThirdSpecialization c i)
      (exactSpecMap (w4OldNative c i)) (exactSpecMap (universalSwitchedOldBase K 2 NamedNativeA34Slots)) :=
  nativeSpec_of_ring_pushout (namedA34ThirdBaseChange_isPushout c i)

theorem namedA34FourthSpec_oldV_cartesian :
    IsPullback (exactSpecMap (three34Coeff c i)) (namedA34PairFourthSpecialization c i)
      (exactSpecMap (w4OldNative c i)) (exactSpecMap (universalSwitchedOldBase K 3 NamedNativeA34Slots)) :=
  nativeSpec_of_ring_pushout (namedA34FourthBaseChange_isPushout c i)

#print axioms namedA34ThirdSpec_principal_cartesian
#print axioms namedA34FourthSpec_principal_cartesian
#print axioms namedA34ThirdSpec_oldV_cartesian
#print axioms namedA34FourthSpec_oldV_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34SpecCartesian
