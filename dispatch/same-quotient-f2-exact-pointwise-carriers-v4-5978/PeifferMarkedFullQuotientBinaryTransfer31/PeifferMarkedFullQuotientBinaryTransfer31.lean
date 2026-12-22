import HigherReconstruction.PeifferMarkedFullQuotientTensorDefect31
import HigherReconstruction.PeifferMarkedFullQuotientBoundaryLift31

/-! Arity two only: the genuine tensor primitive for the product
defect of the same marked full quotient. The last equation records the
cohomological suspension sign, not any higher Stasheff identity. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide BarCoderivation
open scoped TensorProduct
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

def markedFullF2Tensor31 {i j l : ℤ} (e : i+j=l) :
    MarkedFullTensorPair31 W i j →ₗ[k] ↥((full W).W (l-1)) :=
  (markedFullBoundaryLift31 W l).comp (markedFullBoundaryDefectTensor31 W c e)

theorem markedFullF2Tensor_d31 {i j l : ℤ} (e : i+j=l)
    (x : COS.H (full W) i) (y : COS.H (full W) j) :
    (full W).d (markedFullF2Tensor31 W c e (x ⊗ₜ[k] y)).val =
      (markedFullUnary31 W c i x).val * (markedFullUnary31 W c j y).val -
        (markedFullUnary31 W c l (markedFullCohProduct31 W c e x y)).val := by
  let b : MarkedFullBoundary31 W l := markedFullBoundaryDefectTensor31 W c e (x ⊗ₜ[k] y)
  change (full W).d (markedFullBoundaryLift31 W l b).val = _
  exact (markedFullBoundaryLift_read31 W l b).trans
    (congrArg (fun z : MarkedFullCycle31 W l => z.val)
      (markedFullBoundaryDefectTensor_tmul31 W c e x y))

theorem markedFullF2Tensor_unitLeft31 (j : ℤ) (y : COS.H (full W) j) :
    markedFullF2Tensor31 W c (zero_add j) (markedFullUnitClass31 W ⊗ₜ[k] y) = 0 := by
  let b : MarkedFullBoundary31 W j :=
    markedFullBoundaryDefectTensor31 W c (zero_add j) (markedFullUnitClass31 W ⊗ₜ[k] y)
  have hz : b = 0 := Subtype.ext
    ((markedFullBoundaryDefectTensor_tmul31 W c (zero_add j) (markedFullUnitClass31 W) y).trans
      (markedFullBinaryDefect_unitLeft31 W c j y))
  change markedFullBoundaryLift31 W j b = 0
  rw [hz, map_zero]

theorem markedFullF2Tensor_unitRight31 (i : ℤ) (x : COS.H (full W) i) :
    markedFullF2Tensor31 W c (add_zero i) (x ⊗ₜ[k] markedFullUnitClass31 W) = 0 := by
  let b : MarkedFullBoundary31 W i :=
    markedFullBoundaryDefectTensor31 W c (add_zero i) (x ⊗ₜ[k] markedFullUnitClass31 W)
  have hz : b = 0 := Subtype.ext
    ((markedFullBoundaryDefectTensor_tmul31 W c (add_zero i) x (markedFullUnitClass31 W)).trans
      (markedFullBinaryDefect_unitRight31 W c i x))
  change markedFullBoundaryLift31 W i b = 0
  rw [hz, map_zero]

def markedFullSignedF2Tensor31 {i j l : ℤ} (e : i+j=l) :
    MarkedFullTensorPair31 W i j →ₗ[k] ↥((full W).W (l-1)) :=
  koszulSign k (i-1) • markedFullF2Tensor31 W c e

theorem markedFullSignedF2Tensor_d31 {i j l : ℤ} (e : i+j=l)
    (x : COS.H (full W) i) (y : COS.H (full W) j) :
    (full W).d (markedFullSignedF2Tensor31 W c e (x ⊗ₜ[k] y)).val =
      koszulSign k (i-1) •
        ((markedFullUnary31 W c i x).val * (markedFullUnary31 W c j y).val -
          (markedFullUnary31 W c l (markedFullCohProduct31 W c e x y)).val) := by
  change (full W).d
    (koszulSign k (i-1) • (markedFullF2Tensor31 W c e (x ⊗ₜ[k] y)).val) = _
  rw [map_smul, markedFullF2Tensor_d31]

theorem markedFullSignedF2Tensor_units31 (i j : ℤ) (x : COS.H (full W) i)
    (y : COS.H (full W) j) :
    markedFullSignedF2Tensor31 W c (zero_add j) (markedFullUnitClass31 W ⊗ₜ[k] y) = 0 ∧
      markedFullSignedF2Tensor31 W c (add_zero i) (x ⊗ₜ[k] markedFullUnitClass31 W) = 0 := by
  constructor
  · change koszulSign k (0-1) •
      markedFullF2Tensor31 W c (zero_add j) (markedFullUnitClass31 W ⊗ₜ[k] y) = 0
    rw [markedFullF2Tensor_unitLeft31, smul_zero]
  · change koszulSign k (i-1) •
      markedFullF2Tensor31 W c (add_zero i) (x ⊗ₜ[k] markedFullUnitClass31 W) = 0
    rw [markedFullF2Tensor_unitRight31, smul_zero]

#print axioms markedFullF2Tensor_d31
#print axioms markedFullF2Tensor_unitLeft31
#print axioms markedFullF2Tensor_unitRight31
#print axioms markedFullSignedF2Tensor_d31
#print axioms markedFullSignedF2Tensor_units31
end HigherReconstruction.PeifferBar.Adjoined
