import HigherReconstruction.DiagonalSection31CFActualFixedTaylorCornerReindex31

/-! The reindexed finite tail of the actual fixed bracket squares. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

def fixedVertexBinary31 (P : Palette k I) :
    Arrays P →ₗ[k] Arrays P →ₗ[k] Arrays P :=
  bracketL (wt true P.g) 1 1

theorem fixedVertexBinary_read31 (a b : Arrays P) :
    fixedVertexBinary31 P a b = br P .fixed 1 1 a b :=
  bracketL_eval _ _ _ _ _

theorem fixedTaylorBinaryTruncation31 {M : ℤ} (B : ℕ → Arrays P)
    (hb : ∀ i : ℕ, B i ∈ tail P .fixed M (i:ℤ) 1) (m : ℕ) :
    fixedVertexBinary31 P (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) -
      ∑ t ∈ range m, ∑ i ∈ range (t+1), fixedVertexBinary31 P (B i) (B (t-i))
      ∈ tail P .fixed M (m:ℤ) 2 := by
  simp only [map_sum,LinearMap.sum_apply]
  rw [fixedTaylorCornerReindex31 (fun i j => fixedVertexBinary31 P (B i) (B j)) m]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j hj
  have ej := (mem_sdiff.mp hj).2
  simp only [mem_range] at ej
  rw [fixedVertexBinary_read31]
  exact tail_mono P (show (m:ℤ) ≤ i + (j:ℤ) by omega)
    (tail_bracket P (hb i) (hb j))

#print axioms fixedVertexBinary_read31
#print axioms fixedTaylorBinaryTruncation31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
