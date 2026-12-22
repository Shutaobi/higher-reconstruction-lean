import HigherReconstruction.OGChain
import HigherReconstruction.GJCoho

/-! The original coefficient cycle in the ordinary h-adjunction.
The representative is the actual no-h embedding, in degree zero. -/
noncomputable section
namespace HigherReconstruction.PCDual.Ordinary
open CompletedFiltration PCTensor GZ.Jacobi
universe u
variable {k : Type u} [Field k]

def originalPCZeroCoeffCycle (S : PC k) (x : (whole S.space.data.pc).Z 0) :
    Coh.Z S.original := by
  let y : S.original.T := ⟨x.val,contains S.space.data.pc 0 x.property.1⟩
  have hy : y ∈ S.original.gr.C 0 := x.property.1
  exact Coh.cycle S.original y hy

def originalPCNoHCycle (S : PC k) (x : (whole S.space.data.pc).Z 0) :
    Coh.Z S.adjoin :=
  let y := originalPCZeroCoeffCycle S x
  Coh.cycle S.adjoin ((embed S.unit).alg y.val) ((embed S.unit).degree y.property.1)

theorem originalPCNoHCycle_val (S : PC k) (x : (whole S.space.data.pc).Z 0) :
    (originalPCNoHCycle S x).val.val = S.data.pointed.base.f x.val := rfl

#print axioms originalPCNoHCycle_val
end HigherReconstruction.PCDual.Ordinary
end
