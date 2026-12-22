import HigherReconstruction.OddRoofVertexLimit

/-! Finite rectangle-minus-triangle identity, independent of the
Hochschild carrier. It is evaluated at the actual fixed bracket in the
next leaf; this purely additive statement never rewrites heavy arrays. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open Finset
open scoped BigOperators
variable {A : Type} [AddCommGroup A]

theorem fixedTaylorCornerReindex31 (f : ℕ → ℕ → A) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, f j i) -
      (∑ t ∈ range m, ∑ i ∈ range (t+1), f i (t-i)) =
      ∑ i ∈ range m, ∑ j ∈ (range m \ range (m-i)), f i j := by
  rw [sum_comm (f:=fun j i => f i j),triangle f m,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => (sum_sdiff_eq_sub (range_mono (Nat.sub_le m i))).symm)

#print axioms fixedTaylorCornerReindex31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
