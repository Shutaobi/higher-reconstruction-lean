import D5GeoKMNamedNativePivot34Localizations
import D5GeoKMOriginalResidualCanonicalPivotTransition

/-! The literal specialization of the universal A3/A4 switched opens,
factored through the 2841 native opens. These are not maps obtained from
the desired transition identity: each is the localization of its own
already-defined residual specialization over the original VChart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

open W4Universal UniversalResidual W4NativeSpecialization
universe u

abbrev NamedNativeA34Slots : Finset (Fin 4) := changingSlots (2 : Fin 5) (3 : Fin 5)
abbrev UniversalNamedA34ThirdOpen (K : Type u) [Field K] :=
  SwitchedPivot K (2 : Fin 5) NamedNativeA34Slots
abbrev UniversalNamedA34FourthOpen (K : Type u) [Field K] :=
  SwitchedPivot K (3 : Fin 5) NamedNativeA34Slots

variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34SpecializationThirdNativeRing : CommRing (NativePivotAt c i (2 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 2)
local instance namedA34SpecializationFourthNativeRing : CommRing (NativePivotAt c i (3 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 3)

/-- Localize the third residual specialization at the actual q₃ open, not at P_v. -/
def universalA34ThirdToNativeOpen : UniversalNamedA34ThirdOpen K →+* NativeNamedA34ThirdOpen c i :=
  IsLocalization.Away.lift (S := UniversalNamedA34ThirdOpen K)
    (g := (nativeNamedA34ThirdOpenRead c i).comp (residualNative c i 2))
    (pivotSwitchDenominator K 2 NamedNativeA34Slots)
    (IsLocalization.Away.algebraMap_isUnit (S := NativeNamedA34ThirdOpen c i)
      (nativeNamedA34ThirdDen c i))

/-- Localize the fourth residual specialization at the actual p₄ open, not at P_v. -/
def universalA34FourthToNativeOpen : UniversalNamedA34FourthOpen K →+* NativeNamedA34FourthOpen c i :=
  IsLocalization.Away.lift (S := UniversalNamedA34FourthOpen K)
    (g := (nativeNamedA34FourthOpenRead c i).comp (residualNative c i 3))
    (pivotSwitchDenominator K 3 NamedNativeA34Slots)
    (IsLocalization.Away.algebraMap_isUnit (S := NativeNamedA34FourthOpen c i)
      (nativeNamedA34FourthDen c i))

def namedA34SpecializeThird : UniversalNamedA34ThirdOpen K →+* ThirdNextOpen c i :=
  (nativeNamedA34ThirdOpenEquiv c i).toRingHom.comp (universalA34ThirdToNativeOpen c i)

def namedA34SpecializeFourth : UniversalNamedA34FourthOpen K →+* FourthPreviousOpen c i :=
  (nativeNamedA34FourthOpenEquiv c i).toRingHom.comp (universalA34FourthToNativeOpen c i)

theorem namedA34SpecializeThird_read (x : EAt K (2 : Fin 5)) :
    namedA34SpecializeThird c i (openSwitchedPivot K 2 NamedNativeA34Slots x) =
      two34Open c i (nativeThirdNamedEquiv c i (residualNative c i 2 x)) := by
  change nativeNamedA34ThirdOpenEquiv c i (universalA34ThirdToNativeOpen c i
    (algebraMap (EAt K 2) (UniversalNamedA34ThirdOpen K) x)) = _
  rw [universalA34ThirdToNativeOpen, IsLocalization.Away.lift_eq]
  exact nativeNamedA34ThirdOpenEquiv_read c i (residualNative c i 2 x)

theorem namedA34SpecializeFourth_read (x : EAt K (3 : Fin 5)) :
    namedA34SpecializeFourth c i (openSwitchedPivot K 3 NamedNativeA34Slots x) =
      three34Open c i (nativeFourthNamedEquiv c i (residualNative c i 3 x)) := by
  change nativeNamedA34FourthOpenEquiv c i (universalA34FourthToNativeOpen c i
    (algebraMap (EAt K 3) (UniversalNamedA34FourthOpen K) x)) = _
  rw [universalA34FourthToNativeOpen, IsLocalization.Away.lift_eq]
  exact nativeNamedA34FourthOpenEquiv_read c i (residualNative c i 3 x)

theorem namedA34SpecializeThird_p :
    namedA34SpecializeThird c i (openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2)) =
      two34Open c i (thirdPivotP c i) := by
  rw [namedA34SpecializeThird_read, residualNative_P, nativeThirdNamedEquiv_p]

theorem namedA34SpecializeThird_q :
    namedA34SpecializeThird c i (openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2)) =
      two34Open c i (thirdPivotQ c i) := by
  rw [namedA34SpecializeThird_read, residualNative_Q, nativeThirdNamedEquiv_q]

theorem namedA34SpecializeFourth_p :
    namedA34SpecializeFourth c i (openSwitchedPivot K 3 NamedNativeA34Slots (pAt K 3)) =
      three34Open c i (fourthPivotP c i) := by
  rw [namedA34SpecializeFourth_read, residualNative_P, nativeFourthNamedEquiv_p]

theorem namedA34SpecializeFourth_q :
    namedA34SpecializeFourth c i (openSwitchedPivot K 3 NamedNativeA34Slots (qAt K 3)) =
      three34Open c i (fourthPivotQ c i) := by
  rw [namedA34SpecializeFourth_read, residualNative_Q, nativeFourthNamedEquiv_q]

theorem namedA34SpecializeThird_old (a : OldVChart K) :
    namedA34SpecializeThird c i (universalSwitchedOldBase K 2 NamedNativeA34Slots a) =
      two34Coeff c i (w4OldNative c i a) := by
  have h : residualNative c i 2 (oldToResidual K 2 a) =
      nativeAtCoeff c i 2 (w4OldNative c i a) :=
    (DFunLike.congr_fun (residualNative_old_square c i (2 : Fin 5)) a).symm
  change namedA34SpecializeThird c i
    (openSwitchedPivot K 2 NamedNativeA34Slots (oldToResidual K 2 a)) = _
  rw [namedA34SpecializeThird_read, h, nativeThirdNamedEquiv_C]
  rfl

theorem namedA34SpecializeFourth_old (a : OldVChart K) :
    namedA34SpecializeFourth c i (universalSwitchedOldBase K 3 NamedNativeA34Slots a) =
      three34Coeff c i (w4OldNative c i a) := by
  have h : residualNative c i 3 (oldToResidual K 3 a) =
      nativeAtCoeff c i 3 (w4OldNative c i a) :=
    (DFunLike.congr_fun (residualNative_old_square c i (3 : Fin 5)) a).symm
  change namedA34SpecializeFourth c i
    (openSwitchedPivot K 3 NamedNativeA34Slots (oldToResidual K 3 a)) = _
  rw [namedA34SpecializeFourth_read, h, nativeFourthNamedEquiv_C]
  rfl

#print axioms namedA34SpecializeThird_read
#print axioms namedA34SpecializeFourth_read
#print axioms namedA34SpecializeThird_p
#print axioms namedA34SpecializeThird_q
#print axioms namedA34SpecializeFourth_p
#print axioms namedA34SpecializeFourth_q
#print axioms namedA34SpecializeThird_old
#print axioms namedA34SpecializeFourth_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
