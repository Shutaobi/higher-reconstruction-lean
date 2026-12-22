import HigherReconstruction.FTAction
import HigherReconstruction.FUDense

/-!
# Tracking the central constants and time coordinate through the actual affine morphism
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 1600000
universe u
variable {K : Type u} [Field K] {c : K}


variable {B : Type u} [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B]

/-- The given surface action is linear over the original disk.
No coordinate relation beyond this scalar tower is required. -/
def DiskAction (c : K) (B : Type u) [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B] : Prop :=
  ∀ a : Base K, algebraMap (Surface c) B
    (Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C a)) = algebraMap (Base K) B a

theorem time_action (h : DiskAction c B) : TimeAction c B := h t

variable [CharZero K]

theorem constant_germ (a : K) :
    algebraMap (Surface c) (Local.BaseRing c)
      (Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C (PowerSeries.C a))) =
    algebraMap K (Local.BaseRing c) a := by
  rw [algebra_map,morphism_disk,Section.axis_C];rfl

variable [Algebra K (Local.BaseRing c ⊗[Surface c] B)]
  [IsScalarTower K (Local.BaseRing c) (Local.BaseRing c ⊗[Surface c] B)]

set_option maxHeartbeats 900000 in
theorem coin (h : DiskAction c B) (a : K) :
    algebraMap K (Local.BaseRing c ⊗[Surface c] B) a =
      (1:Local.BaseRing c) ⊗ₜ[Surface c] algebraMap (Base K) B (PowerSeries.C a) := by
  rw [IsScalarTower.algebraMap_apply K (Local.BaseRing c),←constant_germ,←h]
  let r : Surface c := Ideal.Quotient.mk (Affine.equation c)
    (MvPolynomial.C (PowerSeries.C a))
  change algebraMap (Local.BaseRing c) _ (algebraMap (Surface c) _ r) =
      inc (Surface c) (Local.BaseRing c) B (algebraMap (Surface c) _ r)
  rw [AlgHom.commutes,IsScalarTower.algebraMap_apply (Surface c) (Local.BaseRing c) (Local.BaseRing c ⊗[Surface c] B)]

#print axioms coin
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

