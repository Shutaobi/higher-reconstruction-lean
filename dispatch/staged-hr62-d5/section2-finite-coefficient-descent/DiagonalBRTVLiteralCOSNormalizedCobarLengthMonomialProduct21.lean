import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthFiltration21

/-! Multiplying the actual ordered clean monomials concatenates their
block lists. Original letter counts therefore add in the same clean
support filtration. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobCleanWord_append21 (xs ys : List (CleanBlock21 u)) :
    normalizedCobCleanWord21 k u (xs++ys) =
      normalizedCobCleanWord21 k u xs * normalizedCobCleanWord21 k u ys := by
  unfold normalizedCobCleanWord21
  rw [List.map_append,List.prod_append]

theorem normalizedCobLengthAtMost_cleanMul21 (xs ys : List (CleanBlock21 u)) {n m : ℕ}
    (hx : (xs.map fun b => b.val.val.length).sum ≤ n)
    (hy : (ys.map fun b => b.val.val.length).sum ≤ m) :
    normalizedCobCleanWord21 k u xs * normalizedCobCleanWord21 k u ys ∈
      normalizedCobLengthAtMost21 k u (n+m) := by
  rw [← normalizedCobCleanWord_append21 u xs ys]
  apply normalizedCobLengthAtMost_cleanWord21
  simpa only [List.map_append,List.sum_append] using Nat.add_le_add hx hy

#print axioms normalizedCobCleanWord_append21
#print axioms normalizedCobLengthAtMost_cleanMul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
