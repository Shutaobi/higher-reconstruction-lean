import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31

/-! The simultaneous kernel of the two original restrictions of
the actual marked κ graph. Both kernels are in the very same
multilinear cochain degree. This is a strict submodule, not a
homotopy fiber or a replacement mixed bar. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

def originalResidueGraphCochainKernelSpace31 (r : ℤ) : Submodule k (multilinearTerms31 (G) r) :=
  LinearMap.ker (actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) r) ⊓
    LinearMap.ker (actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r)

theorem originalResidueGraphCochainKernel_mem31 {r : ℤ} (f : multilinearTerms31 (G) r) :
    f ∈ originalResidueGraphCochainKernelSpace31 S r ↔
      actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) r f = 0 ∧
        actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r f = 0 := by
  simp only [originalResidueGraphCochainKernelSpace31,Submodule.mem_inf,LinearMap.mem_ker]

theorem originalResidueGraphCochainKernel_d_mem31 {r : ℤ} {f : multilinearTerms31 (G) r}
    (hf : f ∈ originalResidueGraphCochainKernelSpace31 S r) :
    multilinearDiff31 (G) r f ∈ originalResidueGraphCochainKernelSpace31 S (r+1) := by
  obtain ⟨hl,hr⟩ := (originalResidueGraphCochainKernel_mem31 S f).mp hf
  refine (originalResidueGraphCochainKernel_mem31 S (multilinearDiff31 (G) r f)).mpr ⟨?_, ?_⟩
  · rw [← actualWalkPull31_comm.{u,u,0,u+1} (Hoch.left_total (F)) r f,hl,map_zero]
  · rw [← actualWalkPull31_comm.{u,u,u+1,u+1} (Hoch.right_total (F)) r f,hr,map_zero]

#print axioms originalResidueGraphCochainKernelSpace31
#print axioms originalResidueGraphCochainKernel_mem31
#print axioms originalResidueGraphCochainKernel_d_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
