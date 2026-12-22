import HigherReconstruction.FVAbstract
import HigherReconstruction.FVGerm
import HigherReconstruction.FVCoin
import HigherReconstruction.FRBase

/-!
# From the affine-algebra tensor product to the literal series quotient
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}


set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1800000

variable [CharZero K]
abbrev GermTensor (c : K) (B : Type u) [Ring B] [Algebra (Surface c) B] :=
  Local.BaseRing c ⊗[Surface c] B

variable {B : Type u} [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B]
  [Algebra K (GermTensor c B)] [IsScalarTower K (Local.BaseRing c) (GermTensor c B)]
  [Module.Finite (Local.BaseRing c) (GermTensor c B)] [Nontrivial (GermTensor c B)]
  {D : Diagram (Weyl.diskArc c) B}

theorem formal_series (p : Presented D) (action : DiskAction c B) :
    ∃ Φ : GermTensor c B ≃ₐ[K] Disk.Quot c,
      (∀ x : B, Φ ((1:Local.BaseRing c) ⊗ₜ[Surface c] x) = p.toSeries (ideal K) x) ∧
      Matched (ideal K) _ (maximal c) _ 13 Φ.toRingEquiv := by
  letI := germ c (GermTensor c B)
  exact tensor_linear p (recognized c) (time_le (time_action action)) (coin action)

#print axioms formal_series
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

