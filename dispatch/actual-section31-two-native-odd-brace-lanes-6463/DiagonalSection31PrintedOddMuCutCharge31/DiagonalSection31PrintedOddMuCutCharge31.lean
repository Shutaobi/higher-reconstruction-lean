import HigherReconstruction.DiagonalSection31PrintedOddProductExponent31

/-! In any cut of an arbitrarily long original odd word, a nonzero
binary product column preserves the total Laurent charge of that
same word. The middle length is detected from the actual multiplication. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedOddNativeMuCutCharge31 {w l m r : List (P.S × ℤ)}
    (hc : (l,m,r) ∈ allCuts w) {z : P.S × ℤ} (hz : z ∈ (mu₁ P m).support) :
    charge true (l ++ ([z] ++ r)) = charge true w := by
  have hq : charge true [z] = charge true m := by
    match m with
    | [] | [_] | _::_::_::_ => simp [mu₁] at hz
    | [a,b] =>
      have h : z ∈ (P.odd.repr (P.odd a * P.odd b)).support := by
        change z ∈ (koszulSign k (wt true P.g a) • P.odd.repr (P.odd a * P.odd b)).support at hz
        exact Finsupp.support_smul hz
      simpa [charge,step] using printedOddProductExponent31 P a b z h
  rw [← cuts_eq hc,charge_append true l ([z] ++ r),charge_append true [z] r,
    charge_append true l (m ++ r),charge_append true m r,hq]

#print axioms printedOddNativeMuCutCharge31
end HigherReconstruction.ContactFormal.HKR
