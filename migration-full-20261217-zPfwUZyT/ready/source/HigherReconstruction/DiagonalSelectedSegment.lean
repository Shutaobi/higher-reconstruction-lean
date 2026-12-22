import HigherReconstruction.DiagonalSelectedCellConvolution
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
universe u w
variable {k : Type u} [Field k] {A : Type w} {N : ℕ}
set_option maxHeartbeats 500000

theorem segment_vanish (m : Ops k A)
    (δ : Fin N → Fin N → Letters k A)
    (hδ : ∀ i j, j ≤ i → δ i j = 0) {n : ℕ} (hn : N ≤ n)
    (pre post : List (Fin N → Fin N → Letters k A)) (i j : Fin N) (w : List A) :
    contract m (pre ++ (List.replicate n δ ++ post)) i j w = 0 := by
  induction pre generalizing i w with
  | nil =>
    simpa only [List.nil_append] using prefix_vanish m δ hδ n post i j w (by omega)
  | cons a pre hp =>
    simp only [List.cons_append,contract]
    apply Finset.sum_eq_zero
    intro v _
    have e : (fun c => contract m (pre ++ (List.replicate n δ ++ post)) v j (w++[c])) = 0 := by
      funext c
      exact hp v (w++[c])
    rw [e]
    simp

#print axioms segment_vanish
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
