import HigherReconstruction.HR67ActualFirstVisitHContract
import HigherReconstruction.QDProject

/-! The zero-slot defect of the actual first-visit operation vanishes
on the kernel of the original deletion chain map. -/
noncomputable section
namespace HigherReconstruction.PCDual.Path.Model
open CompletedFiltration CompletedQuotient PCTensor Pieces.Products
universe u
variable {k V I J : Type u} [Field k] [AddCommGroup V] [Module k V]
  {A : Discrete k V} {D : Pointed A} {q : GradedQuiver I J} {e : I}
  (M : Model q e D)

theorem nativeFirstVisit_mask_zero_of_project (x : D.corners.pieces.Total)
    (hx : M.project.f x = 0) : transpose M.mask (x 0) = 0 := by
  have hc : M.coord (D.cuts.cut (x 0)) = M.coord (0 : Dual k D.cuts.ground) := by
    rw [M.coord_cut, map_zero, ← M.project_apply]
    exact hx
  have hcut : D.cuts.cut (x 0) = 0 := M.coord_inj hc
  apply LinearMap.ext
  intro z
  change D.cuts.cut (x 0) (M.keep z) = 0
  rw [hcut, LinearMap.zero_apply]

theorem nativeFirstVisitH_contract_kernel (x : D.corners.pieces.Total)
    (hx : M.project.f x = 0) :
    D.cuts.replaceH (M.nativeFirstVisitH x) +
      M.nativeFirstVisitH (D.cuts.replaceH x) = x := by
  rw [M.nativeFirstVisitH_contract, M.nativeFirstVisit_mask_zero_of_project x hx,
    map_zero, sub_zero]

theorem nativeFirstVisitH_project (x : D.corners.pieces.Total) :
    M.project.f (M.nativeFirstVisitH x) = 0 := by
  rw [M.project_apply, M.nativeFirstVisitH_zero, map_zero]

theorem nativeReplaceH_project (x : D.corners.pieces.Total) :
    M.project.f (D.cuts.replaceH x) = 0 := by
  rw [M.project_apply, ← M.coord_cut, D.cuts.replacement, D.cuts.cut_edge, map_zero]

#print axioms nativeFirstVisit_mask_zero_of_project
#print axioms nativeFirstVisitH_contract_kernel
#print axioms nativeFirstVisitH_project
#print axioms nativeReplaceH_project
end HigherReconstruction.PCDual.Path.Model
end
