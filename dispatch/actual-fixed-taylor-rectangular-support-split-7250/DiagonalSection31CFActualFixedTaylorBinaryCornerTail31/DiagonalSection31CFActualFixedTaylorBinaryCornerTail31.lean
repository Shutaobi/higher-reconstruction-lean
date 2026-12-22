import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryDefinition31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorCornerReindex31

/-! Isolate the genuine fixed bilinear finite interaction into a narrow
support lemma and an exact algebraic reindex. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

theorem fixedTaylorBinaryCornerTail31 {M : ℤ} (B : ℕ → Arrays P)
    (hb : ∀ i : ℕ, B i ∈ tail P .fixed M (i:ℤ) 1) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ (range m \ range (m-i)), fixedVertexBinary31 P (B i) (B j))
      ∈ tail P .fixed M (m:ℤ) 2 := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j hj
  have ej := (mem_sdiff.mp hj).2
  simp only [mem_range] at ej
  have p : br P .fixed 1 1 (B i) (B j) ∈ tail P .fixed M ((i:ℤ)+(j:ℤ)) 2 :=
    tail_bracket P (hb i) (hb j)
  have h : (m:ℤ) ≤ (i:ℤ)+(j:ℤ) := by omega
  exact (fixedVertexBinary_read31 (B i) (B j)).symm ▸ tail_mono P h p

#print axioms fixedTaylorBinaryCornerTail31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
