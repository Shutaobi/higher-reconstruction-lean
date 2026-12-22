import HigherReconstruction.HR67SameFFiniteCechSheafZeroKernel

/-! The initial fork of the original augmented sheaf Čech sequence
is limiting. Transport the actual kernel limit across the checked
10157 isomorphism and its inverse projection identity. No section
lifting or augmentation monicity is reproved. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (X : Scheme.{u}) [CompactSpace X]

def nativeSameFFiniteStructureCechSheafAugmentation_isKernel :
    IsLimit (KernelFork.ofι (nativeSameFFiniteStructureCechSheafAugmentation X)
      (nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X)) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X 0
  let A := nativeSameFFiniteStructureCechSheafAugmentation X
  let K : KernelFork d := KernelFork.ofι (kernel.ι d) (kernel.condition d)
  let S : KernelFork d := KernelFork.ofι A (nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X)
  let e : K.pt ≅ S.pt := (nativeSameFFiniteCechSheafAugmentationZeroKernelIso X).symm
  have hw : e.hom ≫ S.ι = K.ι := nativeSameFFiniteCechSheafZeroKernelToAugmentation_comp X
  exact IsLimit.ofIsoLimit (show IsLimit K from kernelIsKernel d) (Fork.ext e hw)

#print axioms nativeSameFFiniteStructureCechSheafAugmentation_isKernel
end HigherReconstruction.D5ActualAffine
end
