import D5GeoKMNamedNativePivot34Recognition
import D5GeoKMNamedNativePivot34SwitchDenominators

/-! Natural comparison of the exact adjacent localizations after
specializing to the given old VChart(c,i). The native third chart
inverts the image of the switched coordinate q₃ and the native
fourth chart inverts the image of p₄. Both compared arrows read the
same original quotient classes, without inverting P_v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

open W4Universal UniversalResidual
universe u

private def namedNativeAdjacentAway {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) (y : S) (h : e x = y) :
    Localization.Away x ≃+* Localization.Away y :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x) (T := Submonoid.powers y)
    (Localization.Away x) (Localization.Away y) e (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers h)

private theorem namedNativeAdjacentAway_read {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) (y : S) (h : e x = y) (a : R) :
    namedNativeAdjacentAway e x y h (algebraMap R (Localization.Away x) a) =
      algebraMap S (Localization.Away y) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers x) (T := Submonoid.powers y)
    (S := Localization.Away x) (Q := Localization.Away y) (j := e)
      (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers h) a

variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedAdjacentNativeThirdRing : CommRing (NativePivotAt c i (2 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 2)
local instance namedAdjacentNativeFourthRing : CommRing (NativePivotAt c i (3 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 3)
local instance namedAdjacentNativeThirdTargetRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedAdjacentNativeFourthTargetRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

def nativeNamedA34ThirdDen : NativePivotAt c i (2 : Fin 5) :=
  residualNative c i (2 : Fin 5) (pivotSwitchDenominator K (2 : Fin 5) (changingSlots (2 : Fin 5) (3 : Fin 5)))

def nativeNamedA34FourthDen : NativePivotAt c i (3 : Fin 5) :=
  residualNative c i (3 : Fin 5) (pivotSwitchDenominator K (3 : Fin 5) (changingSlots (2 : Fin 5) (3 : Fin 5)))

theorem nativeNamedA34ThirdDen_q :
    nativeThirdNamedEquiv c i (nativeNamedA34ThirdDen c i) = thirdPivotQ c i := by
  rw [nativeNamedA34ThirdDen, namedNativeA34_third_switch_den, residualNative_Q, nativeThirdNamedEquiv_q]

theorem nativeNamedA34FourthDen_p :
    nativeFourthNamedEquiv c i (nativeNamedA34FourthDen c i) = fourthPivotP c i := by
  rw [nativeNamedA34FourthDen, namedNativeA34_fourth_switch_den, residualNative_P, nativeFourthNamedEquiv_p]

abbrev NativeNamedA34ThirdOpen := Localization.Away (nativeNamedA34ThirdDen c i)
abbrev NativeNamedA34FourthOpen := Localization.Away (nativeNamedA34FourthDen c i)

def nativeNamedA34ThirdOpenRead : NativePivotAt c i (2 : Fin 5) →+* NativeNamedA34ThirdOpen c i :=
  algebraMap _ _
def nativeNamedA34FourthOpenRead : NativePivotAt c i (3 : Fin 5) →+* NativeNamedA34FourthOpen c i :=
  algebraMap _ _

def nativeNamedA34ThirdOpenEquiv : NativeNamedA34ThirdOpen c i ≃+* ThirdNextOpen c i :=
  namedNativeAdjacentAway (nativeThirdNamedEquiv c i) (nativeNamedA34ThirdDen c i) (thirdPivotQ c i)
    (nativeNamedA34ThirdDen_q c i)

def nativeNamedA34FourthOpenEquiv : NativeNamedA34FourthOpen c i ≃+* FourthPreviousOpen c i :=
  namedNativeAdjacentAway (nativeFourthNamedEquiv c i) (nativeNamedA34FourthDen c i) (fourthPivotP c i)
    (nativeNamedA34FourthDen_p c i)

theorem nativeNamedA34ThirdOpenEquiv_read (a : NativePivotAt c i (2 : Fin 5)) :
    nativeNamedA34ThirdOpenEquiv c i (nativeNamedA34ThirdOpenRead c i a) =
      two34Open c i (nativeThirdNamedEquiv c i a) :=
  namedNativeAdjacentAway_read (nativeThirdNamedEquiv c i) (nativeNamedA34ThirdDen c i) (thirdPivotQ c i)
    (nativeNamedA34ThirdDen_q c i) a

theorem nativeNamedA34FourthOpenEquiv_read (a : NativePivotAt c i (3 : Fin 5)) :
    nativeNamedA34FourthOpenEquiv c i (nativeNamedA34FourthOpenRead c i a) =
      three34Open c i (nativeFourthNamedEquiv c i a) :=
  namedNativeAdjacentAway_read (nativeFourthNamedEquiv c i) (nativeNamedA34FourthDen c i) (fourthPivotP c i)
    (nativeNamedA34FourthDen_p c i) a

theorem nativeNamedA34ThirdOpenEquiv_mk (a : MvPolynomial Bool (VChart c i)) :
    nativeNamedA34ThirdOpenEquiv c i (nativeNamedA34ThirdOpenRead c i (nativeAtMk c i (2 : Fin 5) a)) =
      two34Open c i (thirdPivotMk c i a) :=
  (nativeNamedA34ThirdOpenEquiv_read c i (nativeAtMk c i (2 : Fin 5) a)).trans
    (congrArg (two34Open c i) (nativeThirdNamedEquiv_mk c i a))

theorem nativeNamedA34FourthOpenEquiv_mk (a : MvPolynomial Bool (VChart c i)) :
    nativeNamedA34FourthOpenEquiv c i (nativeNamedA34FourthOpenRead c i (nativeAtMk c i (3 : Fin 5) a)) =
      three34Open c i (fourthPivotMk c i a) :=
  (nativeNamedA34FourthOpenEquiv_read c i (nativeAtMk c i (3 : Fin 5) a)).trans
    (congrArg (three34Open c i) (nativeFourthNamedEquiv_mk c i a))

#print axioms nativeNamedA34ThirdDen_q
#print axioms nativeNamedA34FourthDen_p
#print axioms nativeNamedA34ThirdOpenEquiv_mk
#print axioms nativeNamedA34FourthOpenEquiv_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
