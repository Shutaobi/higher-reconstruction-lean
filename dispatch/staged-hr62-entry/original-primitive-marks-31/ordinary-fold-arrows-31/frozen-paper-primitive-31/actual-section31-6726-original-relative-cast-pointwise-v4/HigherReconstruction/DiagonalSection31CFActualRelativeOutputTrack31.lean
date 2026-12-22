import HigherReconstruction.DiagonalSection31CFActualTrackedAxisPolynomial31

/-! The canonical finite Taylor tag is RELATIVE to all ground periods,
whereas a tracked wave removes only its moving part. The inner output
track must therefore restore the base ground periods before assigning the
actual original block motion. This is the same output, not a new axis. -/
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
variable {k I J B : Type} [Field k] [Fintype I] [DecidableEq I]


open scoped BigOperators






def printedCFRelativeOutputTrack31 (P : Palette k I) (m : List (Track J (E P))) (y : E P) :
    Track J (E P) :=
  ((y.1,y.2+(m.map (fun t => t.1.2)).sum),tally m)

theorem printedCFRelativeOutputTrack_eval31 (P : Palette k I)
    (m : List (Track J (E P))) (y : E P) (u : J → k) :
    MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P (printedCFRelativeOutputTrack31 P m y)) =
      (y.2:k) + (m.map (fun x => MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P x))).sum := by
  have hSum (s : List (Track J (E P))) :
      ((s.map (fun t => t.1.2)).sum:k) +
        (s.map (fun x => MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom k) x.2))).sum =
      (s.map (fun x => MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P x))).sum := by
    induction s with
    | nil => simp
    | cons x s ih =>
      have hx : MvPolynomial.eval u (printedCFTrackAxisPolynomial31 P x) =
          (x.1.2:k) + MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom k) x.2) := by
        simp only [printedCFTrackAxisPolynomial31,map_add,MvPolynomial.eval_C]
      simp only [List.map_cons,List.sum_cons]
      rw [hx,← ih]
      ring
  rw [printedCFRelativeOutputTrack31,printedCFTrackInsertedAxisPolynomial31]
  change ((y.2+(m.map (fun t => t.1.2)).sum : ℤ):k) +
      (m.map (fun x => MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom k) x.2))).sum = _
  have hCast : (((m.map (fun z => z.1.2)).sum : ℤ):k) =
      (m.map (fun z => (z.1.2:k))).sum := by
    change Int.castRingHom k ((m.map (fun z => z.1.2)).sum) = _
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    change Int.castRingHom k z.1.2 = (z.1.2:k)
    rfl
  rw [Int.cast_add,add_assoc,hCast]
  exact congrArg (fun z : k => (y.2:k) + z) (hSum m)

#print axioms printedCFRelativeOutputTrack_eval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
