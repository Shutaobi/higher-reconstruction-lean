import HigherReconstruction.DiagonalBRTVActualOriginalResidueSimultaneousCochainKernel31

/-! The actual native differential on the strict simultaneous
kernel, with its square inherited from the unchanged graph
cochain. No lift comparison is assumed or made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
open DiagonalTower (Cochain)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S

def originalResidueGraphCochainKernelD31 (r : ℤ) :
    originalResidueGraphCochainKernelSpace31 S r →ₗ[k]
      originalResidueGraphCochainKernelSpace31 S (r+1) :=
  ((multilinearDiff31 (G) r).comp (originalResidueGraphCochainKernelSpace31 S r).subtype).codRestrict
    (originalResidueGraphCochainKernelSpace31 S (r+1))
    (fun f => originalResidueGraphCochainKernel_d_mem31 S f.property)

theorem originalResidueGraphCochainKernelD_val31 (r : ℤ) (f : originalResidueGraphCochainKernelSpace31 S r) :
    (originalResidueGraphCochainKernelD31 S r f).val = multilinearDiff31 (G) r f.val := rfl

def originalResidueGraphCochainKernel31 : Cochain.{u,u+1} k where
  X r := originalResidueGraphCochainKernelSpace31 S r
  d := originalResidueGraphCochainKernelD31 S
  dd r f := by
    apply Subtype.ext
    change multilinearDiff31 (G) (r+1) (multilinearDiff31 (G) r f.val) = 0
    exact multilinearDiff31_square.{u,u,u+1} f.val

#print axioms originalResidueGraphCochainKernelD_val31
#print axioms originalResidueGraphCochainKernel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
