import HigherReconstruction.HHAngularCFMatrixFormula
import HigherReconstruction.BarDesuspension

/-! The printed S1 bracket lowers the sum of unsuspended source
degrees by one. Thus the actual outer Eq.(9) factor has the same
common sign as the real-insertion side, before the independent
outward −1 moves it to the opposite side. The matrix coefficient's
existing tensor exchange correction is consumed exactly once. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow
open scoped BigOperators Classical
universe z
variable {k : Type z} [Field k]
set_option maxHeartbeats 1400000

theorem cfPrintedA8S1BracketSign31 (s t m : ℤ) (h : t=s-1) :
    koszulSign k ((t-1)*m) = koszulSign k (s*m) := by
  have he : (t-1)*m = s*m+2*(-m) := by rw [h]; ring
  rw [he,BarDesuspension.sign_even]

theorem cfPrintedA8S1MoveOutward31 (s t m : ℤ) (h : t=s-1) (x y : k)
    (eq : koszulSign k (s*m)*x + (-1:k)*koszulSign k ((t-1)*m)*y = 0) :
    koszulSign k (s*m)*x = koszulSign k (s*m)*y := by
  rw [cfPrintedA8S1BracketSign31 (k:=k) s t m h,neg_one_mul,neg_mul,← sub_eq_add_neg] at eq
  exact sub_eq_zero.mp eq

theorem cfActualEq9Sign_beforeTensorExchange31 {I : Type} [Fintype I] [DecidableEq I]
    {b : ℕ} (j : Fin (b+1) → Weight.Key I) (m : ℕ) :
    Weight.χ k (Cross.Matrix.sign9 j m) * Weight.χ k (exchanges b m) =
      koszulSign k (((∑ i, (Grid.deg (j i)+1))-1)*(m:ℤ)) := by
  change koszulSign k (Cross.Matrix.sign9 j m) * koszulSign k (exchanges b m) = _
  rw [← BarMarked.koszulSign_add]
  congr 1
  unfold Cross.Matrix.sign9
  ring

#print axioms cfPrintedA8S1BracketSign31
#print axioms cfPrintedA8S1MoveOutward31
#print axioms cfActualEq9Sign_beforeTensorExchange31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
