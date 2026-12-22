import HigherReconstruction.DiagonalSection31CFActualFixedTaylorDiagonalCount31
import HigherReconstruction.OddRoofVertexDivide

/-! Exact divided coefficients of the fixed Taylor rule. The two
entries in every quadratic term are the original odd/fixed arrays. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

variable (T : FixedCompletedTaylorData31 P o W) (x : HigherReconstruction.ContactFormal.Series.Poly k I)

def FixedCompletedTaylorData31.dividedValue31 (n : ℕ) : Arrays P :=
  (n.factorial:k)⁻¹ • T.repeatedValue31 x n

def FixedCompletedTaylorData31.dividedBinary31 (n : ℕ) : Arrays P :=
  ∑ i ∈ range (n+1), bracketL (wt true P.g) 1 1 (k:=k)
    (T.dividedValue31 x i) (T.dividedValue31 x (n-i))

theorem FixedCompletedTaylorData31.dividedPair31 {i n : ℕ} (hi : i ≤ n) :
    (n.factorial:k)⁻¹ • (n.choose i:k) •
      br P .fixed 1 1 (T.repeatedValue31 x i) (T.repeatedValue31 x (n-i)) =
    bracketL (wt true P.g) 1 1 (k:=k) (T.dividedValue31 x i) (T.dividedValue31 x (n-i)) := by
  have b (a c : Arrays P) :
      bracketL (wt true P.g) 1 1 (k:=k) a c = br P .fixed 1 1 a c :=
    bracketL_eval _ _ _ _ _
  rw [smul_smul,Vertex.factorial k hi,← b,FixedCompletedTaylorData31.dividedValue31,FixedCompletedTaylorData31.dividedValue31,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]

#print axioms FixedCompletedTaylorData31.dividedPair31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
