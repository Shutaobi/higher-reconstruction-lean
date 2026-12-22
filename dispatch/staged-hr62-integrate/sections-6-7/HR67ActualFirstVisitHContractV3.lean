import HigherReconstruction.DGExternal
import HigherReconstruction.QDMask

/-! The first-visit test homotopy on the actual completed h-word product.
Its transpose contracts the h-replacement differential, not yet the
internal arrow differential. The zero-slot defect is the actual mask. -/
noncomputable section
namespace HigherReconstruction.PCDual.Path.Model
open CompletedFiltration CompletedQuotient PCTensor Pieces.Products
universe u
variable {k V I J : Type u} [Field k] [AddCommGroup V] [Module k V]
  {A : Discrete k V} {D : Pointed A} {q : GradedQuiver I J} {e : I}
  (M : Model q e D)

/-- The transpose of the same signed first-visit test merge in each
actual slot, extended by zero at h-count zero. -/
def nativeFirstVisitAt :
    (j : ℕ) → D.corners.pieces.Total →ₗ[k] D.corners.pieces.At j
  | 0 => 0
  | j+1 => (transpose (M.gate.merge.hw j)).comp (LinearMap.proj j)

def nativeFirstVisitH : Module.End k D.corners.pieces.Total :=
  LinearMap.pi M.nativeFirstVisitAt

theorem nativeFirstVisitH_zero (x : D.corners.pieces.Total) :
    M.nativeFirstVisitH x 0 = 0 := rfl

theorem nativeFirstVisitH_succ (x : D.corners.pieces.Total) (j : ℕ) :
    M.nativeFirstVisitH x (j+1) = transpose (M.gate.merge.hw j) (x j) := rfl

private theorem nativeFirstVisit_base_test (z : V) :
    M.gate.merge.hw 0 ((D.cuts.next 0).e z) = M.join (D.p.f z) := by
  change Edge.signed D.l.U.data D.r.U.data M.gate.md
    ((Edge.insert D.cuts.d).e z) = M.join (D.p.f z)
  rw [Edge.insert_apply, Edge.signed, LinearMap.comp_apply]
  change M.gate.md ((Edge.lead D.l.U.data D.r.U.data).e
    ((Edge.lead D.l.U.data D.r.U.data).e (D.cuts.d.f z))) = M.join (D.p.f z)
  rw [Edge.lead_inv]
  change M.gate.md (TensorProduct.map D.l.proj.f D.r.proj.f (D.p.f z)) = _
  exact M.join_proj (D.p.f z)

theorem nativeFirstVisitH_contract_zero (x : D.corners.pieces.Total) :
    @Add.add (Dual k V) inferInstance (D.cuts.replaceH (M.nativeFirstVisitH x) 0)
      (M.nativeFirstVisitH (D.cuts.replaceH x) 0) =
    @Sub.sub (Dual k V) inferInstance (x 0) (transpose M.mask (x 0)) := by
  apply LinearMap.ext
  intro z
  change x 0 (M.gate.merge.hw 0 ((D.cuts.next 0).e z)) + (0 : k) =
    x 0 z - x 0 (M.mask z)
  have hmask : M.mask z = z - M.join (D.p.f z) := rfl
  rw [M.nativeFirstVisit_base_test z, hmask, map_sub, sub_sub_cancel, add_zero]

theorem nativeFirstVisitH_contract_succ (x : D.corners.pieces.Total) (j : ℕ) :
    D.cuts.replaceH (M.nativeFirstVisitH x) (j+1) +
        M.nativeFirstVisitH (D.cuts.replaceH x) (j+1) = x (j+1) := by
  apply LinearMap.ext
  intro z
  change x (j+1) (M.gate.merge.hw (j+1) ((D.cuts.next (j+1)).e z)) +
    x (j+1) ((D.cuts.next j).e (M.gate.merge.hw j z)) = x (j+1) z
  rw [← map_add]
  exact congrArg (x (j+1)) (M.gate.merge.word_identity j z)

/-- First-visit contraction of the actual pure h-replacement. This is
an identity on the product, without a finite-support assumption. -/
theorem nativeFirstVisitH_contract (x : D.corners.pieces.Total) :
    D.cuts.replaceH (M.nativeFirstVisitH x) + M.nativeFirstVisitH (D.cuts.replaceH x) =
      x - put (P:=D.corners.pieces) 0 (transpose M.mask (x 0)) := by
  funext j
  match j with
  | 0 =>
    simpa only [Pi.add_apply, Pi.sub_apply, put_apply] using
      M.nativeFirstVisitH_contract_zero x
  | j+1 =>
    simpa only [Pi.add_apply, Pi.sub_apply, put_other 0 (j+1) (by omega), sub_zero] using
      M.nativeFirstVisitH_contract_succ x j

#print axioms nativeFirstVisitH
#print axioms nativeFirstVisitH_contract_zero
#print axioms nativeFirstVisitH_contract_succ
#print axioms nativeFirstVisitH_contract
end HigherReconstruction.PCDual.Path.Model
end
