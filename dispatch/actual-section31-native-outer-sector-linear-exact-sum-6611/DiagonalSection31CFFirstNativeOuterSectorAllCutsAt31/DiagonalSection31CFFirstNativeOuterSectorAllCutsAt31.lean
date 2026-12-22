import HigherReconstruction.DiagonalSection31CFFirstNativeOuterSectorLinearSum31
import HigherReconstruction.DiagonalSection31CFFirstNativeOuterMuSingleOffsetSum31

/-! The one-sector actual outer linearCombination on the very same
ordered cut list and Laurent target as the inner coefficient. Every
remaining summand keeps its original cut and matching output offset. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open scoped Classical BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

theorem printedCFFirstNativeOuterSectorAllCutsAt31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w : List (B.S × ℤ)) (b v : B.S) (t : ℤ) :
    ((allCuts w).map fun c =>
      koszulSign k ((d-1)*degree (wt true B.g) c.1) *
        (Finsupp.linearCombination k (fun y => mu₁ B (c.1 ++ y::c.2.2))
          (printedCFFirstActualHalfExteriorSector31 B o W d x c.2.1 b))
            (v,2*t+charge true w)).sum =
    ((allCuts w).map fun c =>
      printedCFFirstNativeOuterMuTerm31 B o W d x c b (v,2*t+charge true w) (b,t)).sum := by
  calc
    _ = ((allCuts w).map fun c =>
        ∑ y ∈ (printedCFFirstActualCutColumn31 B o W d x c.2.1 b).support.filter
          (fun y => y.1=b),
            printedCFFirstNativeOuterMuTerm31 B o W d x c b (v,2*t+charge true w) y).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨l,m,r⟩ _
      exact printedCFFirstNativeOuterSectorLinearSum31 B o W d x l m r b (v,2*t+charge true w)
    _ = _ := printedCFFirstNativeOuterMuSingleOffsetSum31 B o W d x w b v t

#print axioms printedCFFirstNativeOuterSectorAllCutsAt31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
