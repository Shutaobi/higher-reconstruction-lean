import HigherReconstruction.DiagonalSection31CFActualFixedTaylorDiagonalDivide31
import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorStar31

/-! These divided blocks converge to the already used literal fixed
star. The zero of arity zero is supplied by the same Taylor rule. -/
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

variable (T : FixedCompletedTaylorData31 P o W) {x : HigherReconstruction.ContactFormal.Series.Poly k I}

theorem FixedCompletedTaylorData31.dividedAtZero31 (x : HigherReconstruction.ContactFormal.Series.Poly k I) :
    T.dividedValue31 x 0 = 0 := by
  simp only [FixedCompletedTaylorData31.dividedValue31,
    FixedCompletedTaylorData31.repeatedValue31,List.replicate_zero,T.zero,smul_zero]

theorem FixedCompletedTaylorData31.dividedBlockRead31 (x : HigherReconstruction.ContactFormal.Series.Poly k I) (m : ℕ) :
    (∑ i ∈ range (m+1),T.dividedValue31 x i) = ∑ i ∈ range m,T.pointRow x i := by
  rw [sum_range_succ',T.dividedAtZero31,add_zero]
  rfl

theorem FixedCompletedTaylorData31.dividedStageTail31
    (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    T.dividedValue31 x n ∈ tail P .fixed (W:ℤ) (n:ℤ) 1 := by
  cases n with
  | zero => rw [T.dividedAtZero31]; exact Submodule.zero_mem _
  | succ n => simpa only [Nat.cast_succ] using T.pointRow_tail hx n

#print axioms FixedCompletedTaylorData31.dividedBlockRead31
#print axioms FixedCompletedTaylorData31.dividedStageTail31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
