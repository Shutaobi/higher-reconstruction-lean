import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAtGrade31
import HigherReconstruction.DiagonalSection31CFActualOddCutArguments31

/-! The precise odd contribution of one inner native letter at one
ordered cut, for two actual components of the same actual CF graph map.
It is the coefficient at the original final Laurent letter.  The two
crossings and the insertion sign become one common crossing and the
original even-origin insertion sign.  The output period and the inner
degree are established by the actual half symbols, not postulated. -/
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
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



theorem printedCFActualTaylorOddCutAtom31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (l m r : List (E P)) (y x : E P) :
    let p := Grid.index ks
    let z : E P := (y.1,2*y.2+charge true m)
    let u := l ++ z::r
    let w := l ++ (m ++ r)
    let ci := MvPolynomial.eval (fun i : Fin m.length => ((m.get i).2:k)/2)
      (printedCFActualTaylorColumn31 A o P ks (fun i => (m.get i).1) y)
    let co := MvPolynomial.eval (fun i : Fin u.length => ((u.get i).2:k)/2)
      (printedCFActualTaylorColumn31 A o P js (fun i => (u.get i).1) x)
    koszulSign k (p * degree (wt true P.g) l) *
      (printedCFActualTaylorHalf31 A o P ks m z *
        printedCFActualTaylorHalf31 A o P js u (x.1,2*(x.2+y.2)+charge true w)) =
      koszulSign k (cross true P.g w + p*origin P.g l) * ci * co := by
  intro p z u w ci co
  have hz : z.2 = charge true m + 2*y.2 := by
    change 2*y.2 + charge true m = _
    exact add_comm _ _
  have ht : 2*(x.2+y.2)+charge true w = 2*x.2+charge true u :=
    printedCFOddCutOutputPeriod31 l m r y x.2
  have hiRead : printedCFActualTaylorHalf31 A o P ks m z =
      koszulSign k (cross true P.g m) * ci :=
    printedCFActualTaylorHalf_at31 A o P ks m y
  have hoRead : printedCFActualTaylorHalf31 A o P js u (x.1,2*(x.2+y.2)+charge true w) =
      koszulSign k (cross true P.g u) * co := by
    rw [ht]
    exact printedCFActualTaylorHalf_at31 A o P js u x
  by_cases hi : printedCFActualTaylorHalf31 A o P ks m z ≠ 0
  · have hg : wt true P.g z = degree (wt true P.g) m + p :=
      printedCFActualTaylorHalfAtGrade31 A o P ks m y hi
    have hphase : koszulSign k (cross true P.g m +
        (cross true P.g u + p*degree (wt true P.g) l)) =
        koszulSign k (cross true P.g w + p*origin P.g l) :=
      printedOddSlotSign31 P.g l m r z p y.2 hg hz
    rw [hiRead,hoRead,← hphase]
    simp only [HigherReconstruction.BarMarked.koszulSign_add]
    ring
  · have hi0 : printedCFActualTaylorHalf31 A o P ks m z = 0 := not_not.mp hi
    have hs : koszulSign k (cross true P.g m) ≠ 0 := by
      unfold koszulSign
      split <;> simp
    have hc : ci = 0 := (mul_eq_zero.mp (hiRead.symm.trans hi0)).resolve_left hs
    simp only [hi0,hc,mul_zero,zero_mul]

#print axioms printedCFActualTaylorOddCutAtom31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
