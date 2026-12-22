import D5GeoKMW4NativePushout
import Mathlib.RingTheory.TensorProduct.Basic

/-!
The tensor coordinate ring of the actual pullback of the universal W4
closed chart along its marked native v-chart maps onto, and is isomorphic
to, the same FourthPivot ring used in the verified adjacent overlaps.
The proof records both original maps, not merely an abstract ring type.
No Pᵥ localization or base change of a scheme-theoretic closure is used.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
open scoped TensorProduct
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance w4UniversalPivotOldAlgebra : Algebra (OldVChart K) (E4 K) :=
  (w4UniversalOldToPivot K).toAlgebra
local instance w4NativeChartOldAlgebra : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance w4NativePivotOldAlgebra : Algebra (OldVChart K) (FourthPivot c i) :=
  ((fourthPivotScalar c i).comp (w4OldNative c i)).toAlgebra

abbrev w4NativeTensor := E4 K ⊗[OldVChart K] VChart c i

local instance w4NativeTensorRing : CommRing (w4NativeTensor c i) :=
  Algebra.TensorProduct.instCommRing

def w4NativeTensorLeft : E4 K →ₐ[OldVChart K] w4NativeTensor c i where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' _ := rfl
def w4NativeTensorRight : VChart c i →ₐ[OldVChart K] w4NativeTensor c i :=
  Algebra.TensorProduct.includeRight

private theorem tensorLegs_agree :
    (w4NativeTensorLeft c i).toRingHom.comp (w4UniversalOldToPivot K) =
      (w4NativeTensorRight c i).toRingHom.comp (w4OldNative c i) :=
  (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap :
    (Algebra.TensorProduct.includeLeftRingHom : E4 K →+* w4NativeTensor c i).comp
      (algebraMap (OldVChart K) (E4 K)) =
      (Algebra.TensorProduct.includeRight : VChart c i →ₐ[OldVChart K] w4NativeTensor c i).toRingHom.comp
        (algebraMap (OldVChart K) (VChart c i)))

private def fourthPivotUniversalAlg : E4 K →ₐ[OldVChart K] FourthPivot c i where
  toRingHom := w4PivotNative c i
  commutes' a := by
    change w4PivotNative c i (w4UniversalOldToPivot K a) =
      fourthPivotScalar c i (w4OldNative c i a)
    exact congrArg (fun f : OldVChart K →+* FourthPivot c i => f a)
      (w4Native_old_square c i).symm

private def fourthPivotNativeAlg : VChart c i →ₐ[OldVChart K] FourthPivot c i where
  toRingHom := fourthPivotScalar c i
  commutes' _ := rfl

def w4NativeTensorToPivot : w4NativeTensor c i →ₐ[OldVChart K] FourthPivot c i :=
  Algebra.TensorProduct.productMap (fourthPivotUniversalAlg c i) (fourthPivotNativeAlg c i)

theorem w4NativeTensorToPivot_left (a : E4 K) :
    w4NativeTensorToPivot c i (w4NativeTensorLeft c i a) = w4PivotNative c i a :=
  Algebra.TensorProduct.productMap_left_apply (fourthPivotUniversalAlg c i) (fourthPivotNativeAlg c i) a

theorem w4NativeTensorToPivot_right (a : VChart c i) :
    w4NativeTensorToPivot c i (w4NativeTensorRight c i a) = fourthPivotScalar c i a :=
  Algebra.TensorProduct.productMap_right_apply (fourthPivotUniversalAlg c i) (fourthPivotNativeAlg c i) a

private def w4NativePivotToTensorRing : FourthPivot c i →+* w4NativeTensor c i :=
  w4NativePivotPushoutLift (S := w4NativeTensor c i) c i (w4NativeTensorLeft c i).toRingHom
    (w4NativeTensorRight c i).toRingHom (tensorLegs_agree c i)

private theorem w4NativePivotToTensor_left (a : E4 K) :
    w4NativePivotToTensorRing c i (w4PivotNative c i a) = w4NativeTensorLeft c i a :=
  congrArg (fun f : E4 K →+* w4NativeTensor c i => f a)
    (w4NativePivotPushoutLift_universal (S := w4NativeTensor c i)
      c i (w4NativeTensorLeft c i).toRingHom
      (w4NativeTensorRight c i).toRingHom (tensorLegs_agree c i))

private theorem w4NativePivotToTensor_right (a : VChart c i) :
    w4NativePivotToTensorRing c i (fourthPivotScalar c i a) = w4NativeTensorRight c i a :=
  congrArg (fun f : VChart c i →+* w4NativeTensor c i => f a)
    (w4NativePivotPushoutLift_old (S := w4NativeTensor c i)
      c i (w4NativeTensorLeft c i).toRingHom
      (w4NativeTensorRight c i).toRingHom (tensorLegs_agree c i))

def w4NativePivotToTensor : FourthPivot c i →ₐ[OldVChart K] w4NativeTensor c i where
  toRingHom := w4NativePivotToTensorRing c i
  commutes' a := by
    change w4NativePivotToTensorRing c i (fourthPivotScalar c i (w4OldNative c i a)) = _
    rw [w4NativePivotToTensor_right]
    exact (w4NativeTensorRight c i).commutes a

private theorem w4TensorBackAfterForward :
    (w4NativePivotToTensor c i).comp (w4NativeTensorToPivot c i) =
      AlgHom.id (OldVChart K) (w4NativeTensor c i) := by
  apply AlgHom.ext
  intro t
  change w4NativePivotToTensorRing c i (w4NativeTensorToPivot c i t) = t
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro a b
    have ht : (a ⊗ₜ[OldVChart K] b : w4NativeTensor c i) =
        w4NativeTensorLeft c i a * w4NativeTensorRight c i b := by
      change _ = (a ⊗ₜ[OldVChart K] (1 : VChart c i)) *
        ((1 : E4 K) ⊗ₜ[OldVChart K] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, map_mul, w4NativeTensorToPivot_left, w4NativeTensorToPivot_right,
      w4NativePivotToTensor_left, w4NativePivotToTensor_right]
  · intro a b ha hb
    calc
      _ = w4NativePivotToTensorRing c i
          (w4NativeTensorToPivot c i a + w4NativeTensorToPivot c i b) :=
        congrArg (w4NativePivotToTensorRing c i)
          ((w4NativeTensorToPivot c i).toRingHom.map_add a b)
      _ = w4NativePivotToTensorRing c i (w4NativeTensorToPivot c i a) +
          w4NativePivotToTensorRing c i (w4NativeTensorToPivot c i b) :=
        (w4NativePivotToTensorRing c i).map_add _ _
      _ = _ := congrArg₂ (· + ·) ha hb

private theorem w4TensorForwardAfterBack_ring :
    (w4NativeTensorToPivot c i).toRingHom.comp (w4NativePivotToTensorRing c i) =
      RingHom.id (FourthPivot c i) := by
  let F := w4PivotNative c i
  let G := fourthPivotScalar c i
  let h : F.comp (w4UniversalOldToPivot K) = G.comp (w4OldNative c i) :=
    (w4Native_old_square c i).symm
  let M := (w4NativeTensorToPivot c i).toRingHom.comp (w4NativePivotToTensorRing c i)
  have hG : M.comp (fourthPivotScalar c i) = G := by
    apply RingHom.ext
    intro a
    change w4NativeTensorToPivot c i (w4NativePivotToTensorRing c i (fourthPivotScalar c i a)) =
      fourthPivotScalar c i a
    rw [w4NativePivotToTensor_right, w4NativeTensorToPivot_right]
  have hF : M.comp (w4PivotNative c i) = F := by
    apply RingHom.ext
    intro a
    change w4NativeTensorToPivot c i (w4NativePivotToTensorRing c i (w4PivotNative c i a)) =
      w4PivotNative c i a
    rw [w4NativePivotToTensor_left, w4NativeTensorToPivot_left]
  exact (w4NativePivotPushoutLift_unique c i F G h M hG hF).trans
    (w4NativePivotPushoutLift_unique c i F G h (RingHom.id (FourthPivot c i)) rfl rfl).symm

private theorem w4TensorForwardAfterBack :
    (w4NativeTensorToPivot c i).comp (w4NativePivotToTensor c i) =
      AlgHom.id (OldVChart K) (FourthPivot c i) := by
  apply AlgHom.ext
  intro a
  exact congrArg (fun f : FourthPivot c i →+* FourthPivot c i => f a)
    (w4TensorForwardAfterBack_ring c i)

/-- Canonical base-change ring identification for the *same* native fourth pivot. -/
def w4NativeTensorEquiv : w4NativeTensor c i ≃ₐ[OldVChart K] FourthPivot c i :=
  AlgEquiv.ofAlgHom (w4NativeTensorToPivot c i) (w4NativePivotToTensor c i)
    (w4TensorForwardAfterBack c i) (w4TensorBackAfterForward c i)

theorem w4NativeTensorEquiv_original_universal (a : E4 K) :
    w4NativeTensorEquiv c i (w4NativeTensorLeft c i a) = w4PivotNative c i a :=
  w4NativeTensorToPivot_left c i a

theorem w4NativeTensorEquiv_original_old (a : VChart c i) :
    w4NativeTensorEquiv c i (w4NativeTensorRight c i a) = fourthPivotScalar c i a :=
  w4NativeTensorToPivot_right c i a

#print axioms w4NativeTensorEquiv
#print axioms w4NativeTensorEquiv_original_universal
#print axioms w4NativeTensorEquiv_original_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
