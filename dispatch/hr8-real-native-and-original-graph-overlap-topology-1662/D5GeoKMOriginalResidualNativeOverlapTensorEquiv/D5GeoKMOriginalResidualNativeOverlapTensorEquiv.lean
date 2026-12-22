import D5GeoKMOriginalResidualNativeOverlapTensorMaps

/-! Actual native localization commutes with the marked change of base
of each original pivot. Both arrows are the concrete maps on the
original VChart and the canonically localized universal pivot. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal W4NativeSpecialization UniversalResidual
open scoped TensorProduct
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5) (J : Finset (Fin 4))

local instance reassocOverlapUniversalAlg : Algebra (OldVChart K) (SwitchedPivot K r J) :=
  ((openSwitchedPivot K r J).comp (oldToResidual K r)).toAlgebra
local instance reassocOverlapBaseAlg : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance reassocOverlapNativeAlg : Algebra (OldVChart K) (NativeSwitchedPivot c i r J) :=
  (((openNativeSwitchedPivot c i r J).comp (nativeAtCoeff c i r)).comp (w4OldNative c i)).toAlgebra
local instance reassocSwTensorRing : CommRing (NativeSwitchedTensor c i r J) :=
  Algebra.TensorProduct.instCommRing

private theorem switchedNative_roundtrip_left_hom :
    (nativeSwitchedToTensorRing c i r J).comp (switchedNativeUniversal c i r J) =
      (switchedTensorLeft c i r J).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pivotSwitchDenominator K r J))
  apply RingHom.ext
  intro a
  change nativeSwitchedToTensorRing c i r J
    (switchedNativeUniversal c i r J (openSwitchedPivot K r J a)) =
      switchedTensorLeft c i r J (openSwitchedPivot K r J a)
  rw [switchedNativeUniversal_read, nativeSwitchedToTensorRing_read, nativeBeforeSwitchToTensor_left]

private theorem switchedNative_roundtrip_left (a : SwitchedPivot K r J) :
    nativeSwitchedToTensorRing c i r J (switchedNativeUniversal c i r J a) =
      switchedTensorLeft c i r J a :=
  DFunLike.congr_fun (switchedNative_roundtrip_left_hom c i r J) a

private theorem switchedNative_tensor_roundtrip :
    (nativeSwitchedToTensor c i r J).comp (switchedTensorToNative c i r J) =
      AlgHom.id (OldVChart K) (NativeSwitchedTensor c i r J) := by
  apply AlgHom.ext
  intro t
  change nativeSwitchedToTensorRing c i r J (switchedTensorToNative c i r J t) = t
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro a b
    have ht : (a ⊗ₜ[OldVChart K] b : NativeSwitchedTensor c i r J) =
        switchedTensorLeft c i r J a * switchedTensorRight c i r J b := by
      change _ = (a ⊗ₜ[OldVChart K] (1 : VChart c i)) *
        ((1 : SwitchedPivot K r J) ⊗ₜ[OldVChart K] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, map_mul, switchedTensorToNative_left, switchedTensorToNative_right,
      switchedNative_roundtrip_left, nativeSwitchedToTensorRing_read, nativeBeforeSwitchToTensor_right]
  · intro a b ha hb
    calc
      _ = nativeSwitchedToTensorRing c i r J
          (switchedTensorToNative c i r J a + switchedTensorToNative c i r J b) :=
        congrArg (nativeSwitchedToTensorRing c i r J)
          ((switchedTensorToNative c i r J).toRingHom.map_add a b)
      _ = nativeSwitchedToTensorRing c i r J (switchedTensorToNative c i r J a) +
          nativeSwitchedToTensorRing c i r J (switchedTensorToNative c i r J b) :=
        (nativeSwitchedToTensorRing c i r J).map_add _ _
      _ = _ := congrArg₂ (· + ·) ha hb

private theorem switchedNative_pivot_roundtrip_ring :
    (switchedTensorToNative c i r J).toRingHom.comp (nativeSwitchedToTensorRing c i r J) =
      RingHom.id (NativeSwitchedPivot c i r J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (nativeSwitchDen c i r J))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change switchedTensorToNative c i r J
      (nativeSwitchedToTensorRing c i r J (openNativeSwitchedPivot c i r J (nativeAtCoeff c i r a))) =
        openNativeSwitchedPivot c i r J (nativeAtCoeff c i r a)
    rw [nativeSwitchedToTensorRing_read, nativeBeforeSwitchToTensor_right, switchedTensorToNative_right]
  · intro j
    cases j
    · change switchedTensorToNative c i r J
        (nativeSwitchedToTensorRing c i r J (openNativeSwitchedPivot c i r J (nativeAtP c i r))) =
          openNativeSwitchedPivot c i r J (nativeAtP c i r)
      rw [← residualNative_P c i r, nativeSwitchedToTensorRing_read, nativeBeforeSwitchToTensor_left,
        switchedTensorToNative_left, switchedNativeUniversal_read]
    · change switchedTensorToNative c i r J
        (nativeSwitchedToTensorRing c i r J (openNativeSwitchedPivot c i r J (nativeAtQ c i r))) =
          openNativeSwitchedPivot c i r J (nativeAtQ c i r)
      rw [← residualNative_Q c i r, nativeSwitchedToTensorRing_read, nativeBeforeSwitchToTensor_left,
        switchedTensorToNative_left, switchedNativeUniversal_read]

private theorem switchedNative_pivot_roundtrip :
    (switchedTensorToNative c i r J).comp (nativeSwitchedToTensor c i r J) =
      AlgHom.id (OldVChart K) (NativeSwitchedPivot c i r J) := by
  apply AlgHom.ext
  intro a
  exact DFunLike.congr_fun (switchedNative_pivot_roundtrip_ring c i r J) a

def actualNativeSwitchedTensorEquiv :
    NativeSwitchedTensor c i r J ≃ₐ[OldVChart K] NativeSwitchedPivot c i r J :=
  AlgEquiv.ofAlgHom (switchedTensorToNative c i r J) (nativeSwitchedToTensor c i r J)
    (switchedNative_pivot_roundtrip c i r J) (switchedNative_tensor_roundtrip c i r J)

theorem actualNativeSwitchedTensorEquiv_original_left (a : SwitchedPivot K r J) :
    actualNativeSwitchedTensorEquiv c i r J (switchedTensorLeft c i r J a) =
      switchedNativeUniversal c i r J a :=
  switchedTensorToNative_left c i r J a
theorem actualNativeSwitchedTensorEquiv_original_right (a : VChart c i) :
    actualNativeSwitchedTensorEquiv c i r J (switchedTensorRight c i r J a) =
      openNativeSwitchedPivot c i r J (nativeAtCoeff c i r a) :=
  switchedTensorToNative_right c i r J a

#print axioms actualNativeSwitchedTensorEquiv
#print axioms actualNativeSwitchedTensorEquiv_original_left
#print axioms actualNativeSwitchedTensorEquiv_original_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
