import D5GeoKMUniversalResidualNativePushout
import Mathlib.RingTheory.TensorProduct.Basic

/-! The exact tensor change of base at each original native residual pivot;
both structural ring arrows are pinned, and nothing above is localized. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal W4NativeSpecialization
open scoped TensorProduct
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

local instance universalPivotAtOldAlgebra : Algebra (OldVChart K) (EAt K r) :=
  (oldToResidual K r).toAlgebra
local instance nativeChartOldAlgebra : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance nativePivotAtOldAlgebra : Algebra (OldVChart K) (NativePivotAt c i r) :=
  ((nativeAtCoeff c i r).comp (w4OldNative c i)).toAlgebra

abbrev NativeTensorAt := EAt K r ⊗[OldVChart K] VChart c i

local instance nativeTensorAtRing : CommRing (NativeTensorAt c i r) :=
  Algebra.TensorProduct.instCommRing

def nativeTensorAtLeft : EAt K r →ₐ[OldVChart K] NativeTensorAt c i r where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' _ := rfl
def nativeTensorAtRight : VChart c i →ₐ[OldVChart K] NativeTensorAt c i r :=
  Algebra.TensorProduct.includeRight

private theorem tensorAtLegs_agree :
    (nativeTensorAtLeft c i r).toRingHom.comp (oldToResidual K r) =
      (nativeTensorAtRight c i r).toRingHom.comp (w4OldNative c i) :=
  (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap :
    (Algebra.TensorProduct.includeLeftRingHom : EAt K r →+* NativeTensorAt c i r).comp
      (algebraMap (OldVChart K) (EAt K r)) =
      (Algebra.TensorProduct.includeRight : VChart c i →ₐ[OldVChart K] NativeTensorAt c i r).toRingHom.comp
        (algebraMap (OldVChart K) (VChart c i)))

private def nativePivotAtUniversalAlg : EAt K r →ₐ[OldVChart K] NativePivotAt c i r where
  toRingHom := residualNative c i r
  commutes' a := by
    change residualNative c i r (oldToResidual K r a) =
      nativeAtCoeff c i r (w4OldNative c i a)
    exact congrArg (fun f : OldVChart K →+* NativePivotAt c i r => f a)
      (residualNative_old_square c i r).symm

private def nativePivotAtOldAlg : VChart c i →ₐ[OldVChart K] NativePivotAt c i r where
  toRingHom := nativeAtCoeff c i r
  commutes' _ := rfl

def nativeTensorAtToPivot : NativeTensorAt c i r →ₐ[OldVChart K] NativePivotAt c i r :=
  Algebra.TensorProduct.productMap (nativePivotAtUniversalAlg c i r) (nativePivotAtOldAlg c i r)

theorem nativeTensorAtToPivot_left (a : EAt K r) :
    nativeTensorAtToPivot c i r (nativeTensorAtLeft c i r a) = residualNative c i r a :=
  Algebra.TensorProduct.productMap_left_apply (nativePivotAtUniversalAlg c i r) (nativePivotAtOldAlg c i r) a

theorem nativeTensorAtToPivot_right (a : VChart c i) :
    nativeTensorAtToPivot c i r (nativeTensorAtRight c i r a) = nativeAtCoeff c i r a :=
  Algebra.TensorProduct.productMap_right_apply (nativePivotAtUniversalAlg c i r) (nativePivotAtOldAlg c i r) a

private def nativePivotAtToTensorRing : NativePivotAt c i r →+* NativeTensorAt c i r :=
  nativeAtPushoutLift (S := NativeTensorAt c i r) c i r (nativeTensorAtLeft c i r).toRingHom
    (nativeTensorAtRight c i r).toRingHom (tensorAtLegs_agree c i r)

private theorem nativePivotAtToTensor_left (a : EAt K r) :
    nativePivotAtToTensorRing c i r (residualNative c i r a) = nativeTensorAtLeft c i r a :=
  congrArg (fun f : EAt K r →+* NativeTensorAt c i r => f a)
    (nativeAtPushoutLift_universal (S := NativeTensorAt c i r)
      c i r (nativeTensorAtLeft c i r).toRingHom
      (nativeTensorAtRight c i r).toRingHom (tensorAtLegs_agree c i r))

private theorem nativePivotAtToTensor_right (a : VChart c i) :
    nativePivotAtToTensorRing c i r (nativeAtCoeff c i r a) = nativeTensorAtRight c i r a :=
  congrArg (fun f : VChart c i →+* NativeTensorAt c i r => f a)
    (nativeAtPushoutLift_old (S := NativeTensorAt c i r)
      c i r (nativeTensorAtLeft c i r).toRingHom
      (nativeTensorAtRight c i r).toRingHom (tensorAtLegs_agree c i r))

def nativePivotAtToTensor : NativePivotAt c i r →ₐ[OldVChart K] NativeTensorAt c i r where
  toRingHom := nativePivotAtToTensorRing c i r
  commutes' a := by
    change nativePivotAtToTensorRing c i r (nativeAtCoeff c i r (w4OldNative c i a)) = _
    rw [nativePivotAtToTensor_right]
    exact (nativeTensorAtRight c i r).commutes a

private theorem nativeTensorAtBackAfterForward :
    (nativePivotAtToTensor c i r).comp (nativeTensorAtToPivot c i r) =
      AlgHom.id (OldVChart K) (NativeTensorAt c i r) := by
  apply AlgHom.ext
  intro t
  change nativePivotAtToTensorRing c i r (nativeTensorAtToPivot c i r t) = t
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro a b
    have ht : (a ⊗ₜ[OldVChart K] b : NativeTensorAt c i r) =
        nativeTensorAtLeft c i r a * nativeTensorAtRight c i r b := by
      change _ = (a ⊗ₜ[OldVChart K] (1 : VChart c i)) *
        ((1 : EAt K r) ⊗ₜ[OldVChart K] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, map_mul, nativeTensorAtToPivot_left, nativeTensorAtToPivot_right,
      nativePivotAtToTensor_left, nativePivotAtToTensor_right]
  · intro a b ha hb
    calc
      _ = nativePivotAtToTensorRing c i r
          (nativeTensorAtToPivot c i r a + nativeTensorAtToPivot c i r b) :=
        congrArg (nativePivotAtToTensorRing c i r)
          ((nativeTensorAtToPivot c i r).toRingHom.map_add a b)
      _ = nativePivotAtToTensorRing c i r (nativeTensorAtToPivot c i r a) +
          nativePivotAtToTensorRing c i r (nativeTensorAtToPivot c i r b) :=
        (nativePivotAtToTensorRing c i r).map_add _ _
      _ = _ := congrArg₂ (· + ·) ha hb

private theorem nativeTensorAtForwardAfterBack_ring :
    (nativeTensorAtToPivot c i r).toRingHom.comp (nativePivotAtToTensorRing c i r) =
      RingHom.id (NativePivotAt c i r) := by
  let F := residualNative c i r
  let G := nativeAtCoeff c i r
  let h : F.comp (oldToResidual K r) = G.comp (w4OldNative c i) :=
    (residualNative_old_square c i r).symm
  let M := (nativeTensorAtToPivot c i r).toRingHom.comp (nativePivotAtToTensorRing c i r)
  have hG : M.comp (nativeAtCoeff c i r) = G := by
    apply RingHom.ext
    intro a
    change nativeTensorAtToPivot c i r (nativePivotAtToTensorRing c i r (nativeAtCoeff c i r a)) =
      nativeAtCoeff c i r a
    rw [nativePivotAtToTensor_right, nativeTensorAtToPivot_right]
  have hF : M.comp (residualNative c i r) = F := by
    apply RingHom.ext
    intro a
    change nativeTensorAtToPivot c i r (nativePivotAtToTensorRing c i r (residualNative c i r a)) =
      residualNative c i r a
    rw [nativePivotAtToTensor_left, nativeTensorAtToPivot_left]
  exact (nativeAtPushoutLift_unique c i r F G h M hG hF).trans
    (nativeAtPushoutLift_unique c i r F G h (RingHom.id (NativePivotAt c i r)) rfl rfl).symm

private theorem nativeTensorAtForwardAfterBack :
    (nativeTensorAtToPivot c i r).comp (nativePivotAtToTensor c i r) =
      AlgHom.id (OldVChart K) (NativePivotAt c i r) := by
  apply AlgHom.ext
  intro a
  exact congrArg (fun f : NativePivotAt c i r →+* NativePivotAt c i r => f a)
    (nativeTensorAtForwardAfterBack_ring c i r)

/-- Canonical base-change ring identification for the *same* native fourth pivot. -/
def nativeTensorAtEquiv : NativeTensorAt c i r ≃ₐ[OldVChart K] NativePivotAt c i r :=
  AlgEquiv.ofAlgHom (nativeTensorAtToPivot c i r) (nativePivotAtToTensor c i r)
    (nativeTensorAtForwardAfterBack c i r) (nativeTensorAtBackAfterForward c i r)

theorem nativeTensorAtEquiv_original_universal (a : EAt K r) :
    nativeTensorAtEquiv c i r (nativeTensorAtLeft c i r a) = residualNative c i r a :=
  nativeTensorAtToPivot_left c i r a

theorem nativeTensorAtEquiv_original_old (a : VChart c i) :
    nativeTensorAtEquiv c i r (nativeTensorAtRight c i r a) = nativeAtCoeff c i r a :=
  nativeTensorAtToPivot_right c i r a

#print axioms nativeTensorAtEquiv
#print axioms nativeTensorAtEquiv_original_universal
#print axioms nativeTensorAtEquiv_original_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
