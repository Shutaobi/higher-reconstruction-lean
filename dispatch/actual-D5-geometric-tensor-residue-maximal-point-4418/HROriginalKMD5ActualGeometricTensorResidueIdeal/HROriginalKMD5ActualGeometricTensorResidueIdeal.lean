import HROriginalKMGeometricTensorResidueIdeal
import HROriginalKMD5ActualGeometricGenericA1

/-! At the exact original generic singular section the geometric
completion ideal used by the A₁ terminal is a true maximal ideal
with residue L.  The residue map is inherited from the original
section and its original fraction-field splitting. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular HROriginalKMTargetSingularAxis
open HigherReconstruction.D5Contact.HROriginalSectionLocalization
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalD5TargetGenericResidueReadAlg :
    letI := originalD5TargetGenericLocalAlgebra c
    OriginalD5TargetGenericLocal c →ₐ[Generic K] Generic K := by
  letI := originalD5TargetGenericLocalAlgebra c
  let r := actualD5TargetAxisRead c
  let s := originalD5TargetDiskRead c
  let hs := originalD5TargetDiskRead_axis_leftInverse c
  refine { sectionRead r with commutes' := ?_ }
  intro z
  change sectionRead r (sectionCoeff r s hs z) = z
  exact RingHom.congr_fun (sectionRead_sectionCoeff r s hs) z

theorem originalD5TargetGenericResidueReadAlg_ker :
    letI := originalD5TargetGenericLocalAlgebra c
    RingHom.ker (originalD5TargetGenericResidueReadAlg c).toRingHom =
      IsLocalRing.maximalIdeal (OriginalD5TargetGenericLocal c) := by
  letI := originalD5TargetGenericLocalAlgebra c
  exact sectionRead_ker (actualD5TargetAxisRead c) (originalD5TargetDiskRead c)
    (originalD5TargetDiskRead_axis_leftInverse c)

variable (L : Type u) [Field L] [Algebra (Generic K) L]

theorem originalD5ActualGeometricTensorIdeal_ker :
    letI := originalD5TargetGenericLocalAlgebra c
    RingHom.ker (geometricTensorResidueRead (Generic K) L (OriginalD5TargetGenericLocal c)
      (originalD5TargetGenericResidueReadAlg c)).toRingHom =
        geometricLocalTensorIdeal (Generic K) L (OriginalD5TargetGenericLocal c) := by
  letI := originalD5TargetGenericLocalAlgebra c
  exact geometricTensorResidueRead_ker (Generic K) L (OriginalD5TargetGenericLocal c)
    (originalD5TargetGenericResidueReadAlg c) (originalD5TargetGenericResidueReadAlg_ker c)

theorem originalD5ActualGeometricTensorIdeal_isMaximal :
    letI := originalD5TargetGenericLocalAlgebra c
    (geometricLocalTensorIdeal (Generic K) L (OriginalD5TargetGenericLocal c)).IsMaximal := by
  letI := originalD5TargetGenericLocalAlgebra c
  exact geometricLocalTensorIdeal_isMaximal (Generic K) L (OriginalD5TargetGenericLocal c)
    (originalD5TargetGenericResidueReadAlg c) (originalD5TargetGenericResidueReadAlg_ker c)

#print axioms originalD5TargetGenericResidueReadAlg_ker
#print axioms originalD5ActualGeometricTensorIdeal_ker
#print axioms originalD5ActualGeometricTensorIdeal_isMaximal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
