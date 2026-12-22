import D5GeoKMOriginalResidualAmbientPivotLocalization
import D5GeoKMUniversalResidualNativePushout
import Mathlib.RingTheory.TensorProduct.Basic

/-! The actual original pivot, its actual completed base, and the same
switching denominator give maps in both directions between localization
after base change and base change after localization. The construction
uses the verified-type pushout and fixes both concrete ring arrows. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal W4NativeSpecialization UniversalResidual
open scoped TensorProduct
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5) (J : Finset (Fin 4))

local instance switchedNativePivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)
local instance switchedNativePivotModule : Module (NativePivotAt c i r) (NativePivotAt c i r) :=
  @Semiring.toModule (NativePivotAt c i r) (Ideal.Quotient.semiring (nativePivotAtIdeal c i r))
local instance switchedNativePivotAction : DistribMulAction (NativePivotAt c i r) (NativePivotAt c i r) :=
  (switchedNativePivotModule c i r).toDistribMulAction

def nativeSwitchDen (r : Fin 5) (J : Finset (Fin 4)) : NativePivotAt c i r :=
  residualNative c i r (pivotSwitchDenominator K r J)
abbrev NativeSwitchedPivot := Localization.Away (nativeSwitchDen c i r J)
def openNativeSwitchedPivot : NativePivotAt c i r →+* NativeSwitchedPivot c i r J :=
  algebraMap _ _

local instance overlapUniversalAlg : Algebra (OldVChart K) (SwitchedPivot K r J) :=
  ((openSwitchedPivot K r J).comp (oldToResidual K r)).toAlgebra
local instance overlapBaseAlg : Algebra (OldVChart K) (VChart c i) := (w4OldNative c i).toAlgebra
local instance overlapNativeAlg : Algebra (OldVChart K) (NativeSwitchedPivot c i r J) :=
  (((openNativeSwitchedPivot c i r J).comp (nativeAtCoeff c i r)).comp (w4OldNative c i)).toAlgebra

abbrev NativeSwitchedTensor := SwitchedPivot K r J ⊗[OldVChart K] VChart c i
local instance swTensorRing : CommRing (NativeSwitchedTensor c i r J) :=
  Algebra.TensorProduct.instCommRing

def switchedTensorLeft : SwitchedPivot K r J →ₐ[OldVChart K] NativeSwitchedTensor c i r J where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' _ := rfl
def switchedTensorRight : VChart c i →ₐ[OldVChart K] NativeSwitchedTensor c i r J :=
  Algebra.TensorProduct.includeRight

private def nativeOpenUniversalLeg : EAt K r →+* NativeSwitchedPivot c i r J :=
  (openNativeSwitchedPivot c i r J).comp (residualNative c i r)
private theorem nativeOpen_den_unit :
    IsUnit (nativeOpenUniversalLeg c i r J (pivotSwitchDenominator K r J)) :=
  IsLocalization.Away.algebraMap_isUnit (S := NativeSwitchedPivot c i r J) (nativeSwitchDen c i r J)

def switchedNativeUniversal : SwitchedPivot K r J →+* NativeSwitchedPivot c i r J :=
  IsLocalization.Away.lift (S := SwitchedPivot K r J) (g := nativeOpenUniversalLeg c i r J)
    (pivotSwitchDenominator K r J) (nativeOpen_den_unit c i r J)
theorem switchedNativeUniversal_read (a : EAt K r) :
    switchedNativeUniversal c i r J (openSwitchedPivot K r J a) =
      openNativeSwitchedPivot c i r J (residualNative c i r a) :=
  IsLocalization.Away.lift_eq (S := SwitchedPivot K r J) (g := nativeOpenUniversalLeg c i r J)
    (pivotSwitchDenominator K r J) (nativeOpen_den_unit c i r J) a

private def switchedNativeUniversalAlg : SwitchedPivot K r J →ₐ[OldVChart K] NativeSwitchedPivot c i r J where
  toRingHom := switchedNativeUniversal c i r J
  commutes' a := by
    change switchedNativeUniversal c i r J (openSwitchedPivot K r J (oldToResidual K r a)) =
      openNativeSwitchedPivot c i r J (nativeAtCoeff c i r (w4OldNative c i a))
    rw [switchedNativeUniversal_read]
    exact congrArg (openNativeSwitchedPivot c i r J)
      (DFunLike.congr_fun (residualNative_old_square c i r).symm a)

private def switchedNativeOldAlg : VChart c i →ₐ[OldVChart K] NativeSwitchedPivot c i r J where
  toRingHom := (openNativeSwitchedPivot c i r J).comp (nativeAtCoeff c i r)
  commutes' _ := rfl

def switchedTensorToNative : NativeSwitchedTensor c i r J →ₐ[OldVChart K] NativeSwitchedPivot c i r J :=
  Algebra.TensorProduct.productMap (switchedNativeUniversalAlg c i r J) (switchedNativeOldAlg c i r J)

theorem switchedTensorToNative_left (a : SwitchedPivot K r J) :
    switchedTensorToNative c i r J (switchedTensorLeft c i r J a) =
      switchedNativeUniversal c i r J a :=
  Algebra.TensorProduct.productMap_left_apply
    (switchedNativeUniversalAlg c i r J) (switchedNativeOldAlg c i r J) a
theorem switchedTensorToNative_right (a : VChart c i) :
    switchedTensorToNative c i r J (switchedTensorRight c i r J a) =
      openNativeSwitchedPivot c i r J (nativeAtCoeff c i r a) :=
  Algebra.TensorProduct.productMap_right_apply
    (switchedNativeUniversalAlg c i r J) (switchedNativeOldAlg c i r J) a

private def switchedTensorFromUniversal : EAt K r →+* NativeSwitchedTensor c i r J :=
  (switchedTensorLeft c i r J).toRingHom.comp (openSwitchedPivot K r J)
/-- Compare the two legs pointwise on an abstract base before using
the literal chart/tensor carriers. Keeping the concrete algebra maps
out of this kernel proof prevents expensive quotient-instance reduction. -/
private theorem composed_algLegs_agree
    {R E U V T : Type u} [CommRing R] [CommRing E] [CommRing U] [CommRing V] [CommRing T]
    [Algebra R U] [Algebra R V] [Algebra R T]
    (left : U →ₐ[R] T) (right : V →ₐ[R] T) (route : E →+* U)
    (baseLeft : R →+* E) (baseRight : R →+* V)
    (hL : ∀ a, route (baseLeft a) = algebraMap R U a)
    (hR : ∀ a, baseRight a = algebraMap R V a) :
    (left.toRingHom.comp route).comp baseLeft = right.toRingHom.comp baseRight := by
  apply RingHom.ext
  intro a
  change left (route (baseLeft a)) = right (baseRight a)
  rw [hL, hR]
  exact (left.commutes a).trans (right.commutes a).symm

private theorem switchedTensorLeft_old_scalar (a : OldVChart K) :
    openSwitchedPivot K r J (oldToResidual K r a) =
      algebraMap (OldVChart K) (SwitchedPivot K r J) a := rfl

private theorem switchedTensorRight_old_scalar (a : OldVChart K) :
    w4OldNative c i a = algebraMap (OldVChart K) (VChart c i) a := rfl

private theorem switchedTensorLegs_agree :
    (switchedTensorFromUniversal c i r J).comp (oldToResidual K r) =
      (switchedTensorRight c i r J).toRingHom.comp (w4OldNative c i) :=
  composed_algLegs_agree (switchedTensorLeft c i r J) (switchedTensorRight c i r J)
    (openSwitchedPivot K r J) (oldToResidual K r) (w4OldNative c i)
    (switchedTensorLeft_old_scalar r J) (switchedTensorRight_old_scalar c i)

private def nativeBeforeSwitchToTensor : NativePivotAt c i r →+* NativeSwitchedTensor c i r J :=
  nativeAtPushoutLift c i r (switchedTensorFromUniversal c i r J) (switchedTensorRight c i r J).toRingHom
    (switchedTensorLegs_agree c i r J)
theorem nativeBeforeSwitchToTensor_left (a : EAt K r) :
    nativeBeforeSwitchToTensor c i r J (residualNative c i r a) =
      switchedTensorLeft c i r J (openSwitchedPivot K r J a) :=
  DFunLike.congr_fun
    (nativeAtPushoutLift_universal c i r (switchedTensorFromUniversal c i r J)
      (switchedTensorRight c i r J).toRingHom (switchedTensorLegs_agree c i r J)) a
theorem nativeBeforeSwitchToTensor_right (a : VChart c i) :
    nativeBeforeSwitchToTensor c i r J (nativeAtCoeff c i r a) = switchedTensorRight c i r J a :=
  DFunLike.congr_fun
    (nativeAtPushoutLift_old c i r (switchedTensorFromUniversal c i r J)
      (switchedTensorRight c i r J).toRingHom (switchedTensorLegs_agree c i r J)) a

private theorem tensorNativeDen_unit :
    IsUnit (nativeBeforeSwitchToTensor c i r J (nativeSwitchDen c i r J)) := by
  rw [nativeSwitchDen, nativeBeforeSwitchToTensor_left]
  exact (IsLocalization.Away.algebraMap_isUnit (S := SwitchedPivot K r J)
    (pivotSwitchDenominator K r J)).map (switchedTensorLeft c i r J).toRingHom

def nativeSwitchedToTensorRing : NativeSwitchedPivot c i r J →+* NativeSwitchedTensor c i r J :=
  IsLocalization.Away.lift (S := NativeSwitchedPivot c i r J) (g := nativeBeforeSwitchToTensor c i r J)
    (nativeSwitchDen c i r J) (tensorNativeDen_unit c i r J)
theorem nativeSwitchedToTensorRing_read (a : NativePivotAt c i r) :
    nativeSwitchedToTensorRing c i r J (openNativeSwitchedPivot c i r J a) =
      nativeBeforeSwitchToTensor c i r J a :=
  IsLocalization.Away.lift_eq (S := NativeSwitchedPivot c i r J) (g := nativeBeforeSwitchToTensor c i r J)
    (nativeSwitchDen c i r J) (tensorNativeDen_unit c i r J) a

def nativeSwitchedToTensor : NativeSwitchedPivot c i r J →ₐ[OldVChart K] NativeSwitchedTensor c i r J where
  toRingHom := nativeSwitchedToTensorRing c i r J
  commutes' a := by
    change nativeSwitchedToTensorRing c i r J
      (openNativeSwitchedPivot c i r J (nativeAtCoeff c i r (w4OldNative c i a))) = _
    rw [nativeSwitchedToTensorRing_read, nativeBeforeSwitchToTensor_right]
    exact (switchedTensorRight c i r J).commutes a

#print axioms switchedNativeUniversal_read
#print axioms switchedTensorToNative_left
#print axioms switchedTensorToNative_right
#print axioms nativeSwitchedToTensorRing_read
#print axioms nativeSwitchedToTensor

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
