import HigherReconstruction.DiagonalSection31CFActualTrackHalfMatch31
import HigherReconstruction.DiagonalSection31CFActualRelativeOutputTrack31
import HigherReconstruction.DiagonalSection31CFActualOddCutArguments31

/-! After one actual contiguous odd insertion, the original outer
ground word is matched by the same tracks, with precisely the inner
relative output track in the inserted slot. Original left and right
ground sites keep their same affine exponents. -/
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





theorem printedCFTrackHalfMatch_insert31 (P : Palette k I) (u : J → k)
    {l m r : List (Track J (E P))} {lo mo ro : List (E P)}
    (hl : printedCFTrackHalfMatch31 P u l lo) (hm : printedCFTrackHalfMatch31 P u m mo)
    (hr : printedCFTrackHalfMatch31 P u r ro) (y : E P) :
    printedCFTrackHalfMatch31 P u (l ++ printedCFRelativeOutputTrack31 P m y::r)
      (lo ++ (y.1,2*y.2+charge true mo)::ro) := by
  let z : E P := (y.1,2*y.2+charge true mo)
  have hz : z.2 = charge true mo + 2*y.2 := by
    change 2*y.2+charge true mo = _
    exact add_comm _ _
  have hAxis : MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P
        (printedCFRelativeOutputTrack31 P m y)) = (z.2:k)/2 := by
    rw [printedCFRelativeOutputTrack_eval31,printedCFTrackHalfMatch_sum31 P u hm,
      printedOddHalfSlotArgument31 (k:=k) mo z y.2 hz]
    exact add_comm _ _
  have htail : printedCFTrackHalfMatch31 P u
      (printedCFRelativeOutputTrack31 P m y::r) (z::ro) :=
    List.Forall₂.cons ⟨rfl,hAxis⟩ hr
  exact printedCFTrackHalfMatch_append31 P u hl htail

#print axioms printedCFTrackHalfMatch_insert31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
