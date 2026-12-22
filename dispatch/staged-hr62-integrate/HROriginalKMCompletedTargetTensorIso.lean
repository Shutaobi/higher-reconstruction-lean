import HROriginalKMTensorUnitTarget
import HROriginalKMOriginalArcChartCompletedRings

/-! The second target itself is its literal completed ring, with
structure morphism from the affine contraction target of the arc.
The tensor is over that actual contraction, not over the disk. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedTargetTensorIso

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMTensorUniversalTools HROriginalKMTensorUnitTarget
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K)

abbrev completedTargetTensor : Type u :=
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  Local.BaseRing c ⊗[Surface c] Surface c

instance completedTargetTensorCommRing : CommRing (completedTargetTensor c) := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact inferInstanceAs (CommRing (Local.BaseRing c ⊗[Surface c] Surface c))

def completedTargetTensor_from_completion : Local.BaseRing c →+* completedTargetTensor c := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact tensorLeftRing (Surface c) (Local.BaseRing c) (Surface c)

def completedTargetTensor_from_arc_target : Surface c →+* completedTargetTensor c := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact tensorRightRing (Surface c) (Local.BaseRing c) (Surface c)

def completedTargetTensorEquiv : completedTargetTensor c ≃+* Local.BaseRing c := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact tensorUnitTargetEquiv (Surface c) (Local.BaseRing c)

theorem completedTargetTensorEquiv_reads_completion (a : Local.BaseRing c) :
    completedTargetTensorEquiv c (completedTargetTensor_from_completion c a) = a := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact tensorUnitToBase_reads_left (Surface c) (Local.BaseRing c) a

theorem completedTargetTensorEquiv_reads_arc_target (b : Surface c) :
    completedTargetTensorEquiv c (completedTargetTensor_from_arc_target c b) = morphism c b := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact tensorUnitToBase_reads_right (Surface c) (Local.BaseRing c) b

def completedTargetTensorAlgEquiv :
    letI : Algebra (Local.BaseRing c) (completedTargetTensor c) := (completedTargetTensor_from_completion c).toAlgebra
    completedTargetTensor c ≃ₐ[Local.BaseRing c] Local.BaseRing c := by
  letI : Algebra (Local.BaseRing c) (completedTargetTensor c) := (completedTargetTensor_from_completion c).toAlgebra
  exact ⟨completedTargetTensorEquiv c, completedTargetTensorEquiv_reads_completion c⟩

#print axioms completedTargetTensorEquiv
#print axioms completedTargetTensorEquiv_reads_completion
#print axioms completedTargetTensorEquiv_reads_arc_target
#print axioms completedTargetTensorAlgEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedTargetTensorIso
