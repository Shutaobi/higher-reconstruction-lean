import HigherReconstruction.DiagonalWalkRelativePrismCutArithmetic31

/-! The exact finite reindexing between left cuts of a collapsed
word and retained left cuts of the old word. The omitted seam
is a position, not a different native input. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

def collapseCutEquiv31 (l q : ℕ) :
    Fin (collapseLeftCount31 l q+1) ≃ {i : Fin (l+1) // i.val≠q+1} where
  toFun j := by
    have hj : j.val≤collapseLeftCount31 l q := by have h := j.isLt; omega
    have h := collapseCutUp_bounds31 hj
    exact ⟨⟨collapseCutUp31 q j.val, by have e := h.1; omega⟩,h.2⟩
  invFun i := by
    have hi : i.val.val≤l := by have h := i.val.isLt; omega
    have h := collapseCutDown_bound31 hi i.property
    exact ⟨collapseCutDown31 q i.val.val, by omega⟩
  left_inv j := Fin.ext (collapseCutDownUp31 q j.val)
  right_inv i := Subtype.ext (Fin.ext (collapseCutUpDown31 q i.val.val i.property))

theorem collapseCutEquiv_val31 (l q : ℕ) (j : Fin (collapseLeftCount31 l q+1)) :
    ((collapseCutEquiv31 l q) j).val.val = collapseCutUp31 q j.val := rfl

#print axioms collapseCutEquiv31
#print axioms collapseCutEquiv_val31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
