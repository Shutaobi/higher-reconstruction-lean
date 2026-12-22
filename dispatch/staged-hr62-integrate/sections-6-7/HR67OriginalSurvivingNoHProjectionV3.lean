import HigherReconstruction.HR67OriginalPCNoHCohRepresentative

/-! The actual final deletion map in the ordinary bridge reads every
surviving coordinate of a no-h representative from its original
coefficient, with no length cutoff. -/
noncomputable section
namespace HigherReconstruction.PCDual.Ordinary.Surviving
open CompletedFiltration CompletedQuotient PCTensor
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {e : I}
    (S : PC k) (M : Path.Model q e S.data.pointed)

theorem originalPCNoHCycle_projection_coeff (x : (whole S.space.data.pc).Z 0)
    (p : q.Miss e) :
    ((projection M S.unit).alg (originalPCNoHCycle S x).val).val p = x.val (M.b p.val) := by
  calc
    _ = (originalPCNoHCycle S x).val.val 0 (M.b p.val) :=
      values M S.unit (originalPCNoHCycle S x).val p
    _ = _ := by
      rw [originalPCNoHCycle_val]
      change (Pieces.Products.put (P:=S.data.pointed.corners.pieces) 0 x.val) 0 (M.b p.val) =
        x.val (M.b p.val)
      rw [Pieces.Products.put_apply]
      rfl

#print axioms originalPCNoHCycle_projection_coeff
end HigherReconstruction.PCDual.Ordinary.Surviving
end
