import HROriginalKMTensorUnitCarrier
import HROriginalKMOriginalArcChartCompletedRings

/-! The second target itself is its literal completed ring, with
structure morphism from the affine contraction target of the arc.
The tensor is over that actual contraction, not over the disk. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedTargetTensorIso

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMTensorUnitTarget HROriginalKMTensorUnitCarrier
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K)

abbrev completedTargetTensor : Type u :=
  @unitTargetCarrier (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c)

instance completedTargetTensorCommRing : CommRing (completedTargetTensor c) :=
  @unitTargetCarrierRing (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c)

def completedTargetTensor_from_completion : Local.BaseRing c →+* completedTargetTensor c :=
  @unitTargetFromBase (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c)

def completedTargetTensor_from_arc_target : Surface c →+* completedTargetTensor c :=
  @unitTargetFromOld (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c)

def completedTargetTensorEquiv : completedTargetTensor c ≃+* Local.BaseRing c :=
  @tensorUnitTargetEquiv (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c)

theorem completedTargetTensorEquiv_reads_completion (a : Local.BaseRing c) :
    completedTargetTensorEquiv c (completedTargetTensor_from_completion c a) = a :=
  @unitTargetEquiv_reads_base (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c) a

theorem completedTargetTensorEquiv_reads_arc_target (b : Surface c) :
    completedTargetTensorEquiv c (completedTargetTensor_from_arc_target c b) = morphism c b :=
  @unitTargetEquiv_reads_old (Surface c) (Local.BaseRing c) _ _ (completedOriginalTargetAlgebra c) b

def completedTargetTensorAlgEquiv :
    letI : Algebra (Local.BaseRing c) (completedTargetTensor c) := (completedTargetTensor_from_completion c).toAlgebra
    completedTargetTensor c ≃ₐ[Local.BaseRing c] Local.BaseRing c := by
  letI : Algebra (Local.BaseRing c) (completedTargetTensor c) := (completedTargetTensor_from_completion c).toAlgebra
  exact {
    toRingEquiv := completedTargetTensorEquiv c
    commutes' := completedTargetTensorEquiv_reads_completion c
  }

#print axioms completedTargetTensorEquiv
#print axioms completedTargetTensorEquiv_reads_completion
#print axioms completedTargetTensorEquiv_reads_arc_target
#print axioms completedTargetTensorAlgEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedTargetTensorIso
