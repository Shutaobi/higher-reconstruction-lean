import HROriginalKMCompletedActualResidueNakayama
import HROriginalKMResidueTensorQuotientRead

/-! The finite module read of the named top-degree exact
base-change theorem: over the same R_c, a finite module
vanishes if its tensor along the actual residue c map vanishes.
No object for R¹ of the completed contraction is posited. -/
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.HROriginalKMResidueTensorQuotientRead
universe u v
variable {K : Type u} [Field K] [CharZero K] (c : K)

def actualCompletedResidueAlgebra : Algebra (Local.BaseRing c) K := (residue c).toAlgebra
attribute [local instance] actualCompletedResidueAlgebra

theorem actualCompletedResidueAlgebra_scalar : algebraMap (Local.BaseRing c) K = residue c := rfl

theorem originalCompletedFiniteModule_zero_of_residue_tensor (M : Type v)
    [AddCommGroup M] [Module (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M]
    (h : Subsingleton (K ⊗[Local.BaseRing c] M)) : Subsingleton M :=
  originalCompletedFiniteModule_zero_of_residue_quotient c M
    (subsingleton_residueQuotient_of_tensor M (originalCompletedClosedGroundRead_surjective c) h)

#print axioms actualCompletedResidueAlgebra_scalar
#print axioms originalCompletedFiniteModule_zero_of_residue_tensor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
