import HigherReconstruction.DiagonalSection31CFActualTrackHalfMatch31
import HigherReconstruction.HHBarUnfoldCliff

/-! Integer axes supply the actual even-locus instance of the same
track/half-word match. Each shifted even exponent is doubled literally;
its half evaluates back to precisely the same affine axis value. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators






theorem printedCFTrackHalfMatch_onInteger31 (P : Palette k I) (u : Var J)
    (m : List (Track J (E P))) :
    printedCFTrackHalfMatch31 P (fun p => (u p:k)) m (twiceInput (m.map (readG u))) := by
  unfold printedCFTrackHalfMatch31
  induction m with
  | nil => exact .nil
  | cons x m ih =>
    let y := readG u x
    have h : MvPolynomial.eval (fun p => (u p:k)) (printedCFTrackAxisPolynomial31 P x) =
        (((y.1,2*y.2) : E P).2:k)/2 := by
      rw [printedCFTrackAxisPolynomialAtInt31]
      change (y.2:k) = (((2*y.2 : ℤ):k))/2
      rw [Int.cast_mul,show ((2:ℤ):k) = 2 by norm_num]
      exact (eq_div_iff (by norm_num : (2:k) ≠ 0)).mpr (mul_comm _ _)
    exact .cons ⟨rfl,h⟩ ih

#print axioms printedCFTrackHalfMatch_onInteger31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
