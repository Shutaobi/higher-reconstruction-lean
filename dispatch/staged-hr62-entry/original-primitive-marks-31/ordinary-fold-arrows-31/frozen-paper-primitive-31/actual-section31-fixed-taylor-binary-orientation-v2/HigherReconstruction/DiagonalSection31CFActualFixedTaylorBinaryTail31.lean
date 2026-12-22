import HigherReconstruction.OddRoofVertexLimit

/-! The finite triangular comparison for the actual fixed bracket.
The omitted pairs have total positive weight at least the cutoff. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem fixedTaylorBinaryTruncation31 {M : ℤ} (B : ℕ → Arrays P)
    (hb : ∀ i : ℕ, B i ∈ tail P .fixed M (i:ℤ) 1) (m : ℕ) :
    bracketL (wt true P.g) 1 1 (k:=k)
        (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) -
      ∑ t ∈ range m, ∑ i ∈ range (t+1),
        bracketL (wt true P.g) 1 1 (k:=k) (B i) (B (t-i))
      ∈ tail P .fixed M (m:ℤ) 2 := by
  let b := bracketL (wt true P.g) 1 1 (k:=k)
  have hB (a c : Arrays P) : b a c = br P .fixed 1 1 a c :=
    bracketL_eval _ _ _ _ _
  change b (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) -
    ∑ t ∈ range m, ∑ i ∈ range (t+1), b (B i) (B (t-i)) ∈
      tail P .fixed M (m:ℤ) 2
  simp only [map_sum,LinearMap.sum_apply]
  have orient :
      (∑ i ∈ range m, ∑ j ∈ range m, b (B j) (B i)) =
        ∑ i ∈ range m, ∑ j ∈ range m, b (B i) (B j) :=
    sum_comm
  rw [orient,triangle (fun i j => b (B i) (B j)),← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [← Finset.sum_sdiff_eq_sub (range_mono (Nat.sub_le m i))]
  apply Submodule.sum_mem
  intro j hj
  have ej := (mem_sdiff.mp hj).2
  simp only [mem_range] at ej
  rw [hB]
  exact tail_mono P (show (m:ℤ) ≤ i + (j:ℤ) by omega)
    (tail_bracket P (hb i) (hb j))

#print axioms fixedTaylorBinaryTruncation31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
