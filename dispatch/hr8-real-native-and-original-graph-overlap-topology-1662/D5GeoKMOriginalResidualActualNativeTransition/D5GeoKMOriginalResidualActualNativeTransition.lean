import D5GeoKMOriginalResidualCanonicalPivotTransition
import D5GeoKMOriginalResidualNativeOverlapTensorEquiv

/-! Actual native transition across an original residual overlap, via
the real graph-quotient transition and change of base along the same
C_v → VChart. Both old/native and universal coordinate legs are read
back explicitly, not inferred from an unnamed isomorphism. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal W4NativeSpecialization UniversalResidual
open scoped TensorProduct
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5) (hrs : r ≤ s)

local instance transitionUniversalOverlapAlg (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (SwitchedPivot K r J) :=
  (universalSwitchedOldBase K r J).toAlgebra
local instance transitionOldOverlapAlg : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance transitionNativeOverlapAlg (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (NativeSwitchedPivot c i r J) :=
  (((openNativeSwitchedPivot c i r J).comp (nativeAtCoeff c i r)).comp (w4OldNative c i)).toAlgebra

private def nativeOverlapTensorTransition :
    NativeSwitchedTensor c i r (changingSlots r s) ≃ₐ[OldVChart K]
      NativeSwitchedTensor c i s (changingSlots r s) :=
  Algebra.TensorProduct.congr (originalSwitchedPivotTransitionAlg K r s hrs)
    (AlgEquiv.refl (OldVChart K) (VChart c i))

private theorem nativeOverlapTensorTransition_right (a : VChart c i) :
    nativeOverlapTensorTransition c i r s hrs (switchedTensorRight c i r (changingSlots r s) a) =
      switchedTensorRight c i s (changingSlots r s) a := by
  change nativeOverlapTensorTransition c i r s hrs
    ((1 : SwitchedPivot K r (changingSlots r s)) ⊗ₜ[OldVChart K] a) =
      ((1 : SwitchedPivot K s (changingSlots r s)) ⊗ₜ[OldVChart K] a)
  simp [nativeOverlapTensorTransition]

private theorem nativeOverlapTensorTransition_left (a : SwitchedPivot K r (changingSlots r s)) :
    nativeOverlapTensorTransition c i r s hrs (switchedTensorLeft c i r (changingSlots r s) a) =
      switchedTensorLeft c i s (changingSlots r s) (originalSwitchedPivotTransition K r s hrs a) := by
  change nativeOverlapTensorTransition c i r s hrs
    (a ⊗ₜ[OldVChart K] (1 : VChart c i)) =
      (originalSwitchedPivotTransition K r s hrs a) ⊗ₜ[OldVChart K] (1 : VChart c i)
  simp [nativeOverlapTensorTransition, originalSwitchedPivotTransitionAlg]

def actualNativeOriginalOverlapTransition :
    NativeSwitchedPivot c i r (changingSlots r s) ≃ₐ[OldVChart K]
      NativeSwitchedPivot c i s (changingSlots r s) :=
  ((actualNativeSwitchedTensorEquiv c i r (changingSlots r s)).symm.trans
    (nativeOverlapTensorTransition c i r s hrs)).trans
      (actualNativeSwitchedTensorEquiv c i s (changingSlots r s))

theorem actualNativeOriginalOverlapTransition_old (a : VChart c i) :
    actualNativeOriginalOverlapTransition c i r s hrs
      (openNativeSwitchedPivot c i r (changingSlots r s) (nativeAtCoeff c i r a)) =
        openNativeSwitchedPivot c i s (changingSlots r s) (nativeAtCoeff c i s a) := by
  let J := changingSlots r s
  change actualNativeSwitchedTensorEquiv c i s J (nativeOverlapTensorTransition c i r s hrs
    ((actualNativeSwitchedTensorEquiv c i r J).symm
      (openNativeSwitchedPivot c i r J (nativeAtCoeff c i r a)))) = _
  rw [← actualNativeSwitchedTensorEquiv_original_right c i r J a, AlgEquiv.symm_apply_apply,
    nativeOverlapTensorTransition_right, actualNativeSwitchedTensorEquiv_original_right]

theorem actualNativeOriginalOverlapTransition_universal (a : SwitchedPivot K r (changingSlots r s)) :
    actualNativeOriginalOverlapTransition c i r s hrs
      (switchedNativeUniversal c i r (changingSlots r s) a) =
        switchedNativeUniversal c i s (changingSlots r s)
          (originalSwitchedPivotTransition K r s hrs a) := by
  let J := changingSlots r s
  change actualNativeSwitchedTensorEquiv c i s J (nativeOverlapTensorTransition c i r s hrs
    ((actualNativeSwitchedTensorEquiv c i r J).symm (switchedNativeUniversal c i r J a))) = _
  rw [← actualNativeSwitchedTensorEquiv_original_left c i r J a, AlgEquiv.symm_apply_apply,
    nativeOverlapTensorTransition_left, actualNativeSwitchedTensorEquiv_original_left]

#print axioms actualNativeOriginalOverlapTransition
#print axioms actualNativeOriginalOverlapTransition_old
#print axioms actualNativeOriginalOverlapTransition_universal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
