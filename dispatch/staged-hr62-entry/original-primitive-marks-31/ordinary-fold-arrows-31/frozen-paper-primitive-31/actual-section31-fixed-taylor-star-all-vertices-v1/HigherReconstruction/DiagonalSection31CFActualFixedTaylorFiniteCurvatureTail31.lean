import HigherReconstruction.DiagonalSection31CFActualFixedTaylorFiniteCurvature31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorAdicBlocks31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryTail31

/-! The curvature of a literal finite divided block has tail at its
exact cutoff. There are no comparisons with a substituted even block. -/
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

theorem FixedCompletedTaylorData31.finiteCurvatureTail31 (T : FixedCompletedTaylorData31 P o W)
    (x : Left o W k) (m : ℕ) :
    curvature P .fixed (∑ i ∈ range m,T.dividedValue31 x.val i) ∈
      tail P .fixed (W:ℤ) (m:ℤ) 2 := by
  let z : Arrays P := �� i ∈ range m,T.dividedValue31 x.val i
  let b := bracketL (wt true P.g) 1 1 (k:=k)
  let q : Arrays P := ∑ i ∈ range m,T.dividedBinary31 x.val i
  have hx := ((Weight.point_iff o x.val).mp x.property).1
  have hh : b z z - q ∈ tail P .fixed (W:ℤ) (m:ℤ) 2 :=
    fixedTaylorBinaryTruncation31 (P:=P) (T.dividedValue31 x.val)
      (T.dividedStageTail31 hx) m
  have eq : dAt P .fixed 1 z + (2:k)⁻¹ • q = 0 := T.finiteCurvature31 x m
  have eb : b z z = br P .fixed 1 1 z z := bracketL_eval _ _ _ _ _
  change curvature P .fixed z ∈ _
  have c : curvature P .fixed z = (2:k)⁻¹ • (b z z - q) := by
    calc
      curvature P .fixed z = dAt P .fixed 1 z + (2:k)⁻¹ • b z z := by rw [curvature,eb]
      _ = (dAt P .fixed 1 z + (2:k)⁻¹ • q) + (2:k)⁻¹ • (b z z-q) := by
        rw [smul_sub]
        abel
      _ = (2:k)⁻¹ • (b z z-q) := by rw [eq,zero_add]
  rw [c]
  exact Submodule.smul_mem _ _ hh

#print axioms FixedCompletedTaylorData31.finiteCurvatureTail31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
