import HigherReconstruction.DiagonalSection31CFActualTwoRowPhase31

/-! Laurent motion of the actual two-input CF Taylor map. The aerial
keys are fixed (including their profiles); the ground periods vary jointly
with the original tracked-word shifts. Mixed keys are not replaced by a
cubic row. Only the even suspension sign is constant under this motion. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFTwoTaylorOperator31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) :
    Operator P (0 : Move J) (fun _ => TaylorAt A o P [i,j]) := by
  intro w
  let C := Cubic.selected A o P
  let js : List (Track J (Key I)) := [(i,0),(j,0)]
  have hjs : tally js = 0 := by simp [tally,js]
  have fixedKey (a : Key I) (u : Var J) : readK u (a, (0 : Move J)) = a := by
    cases a
    simp [readK]
  have hk (u : Var J) : js.map (readK u) = [i,j] := by
    change [readK u (i,0),readK u (j,0)] = [i,j]
    simp only [fixedKey]
  have op : Operator P (tally js) (fun u => C.map (js.map (readK u))) := C.regular js
  have h := op w
  change Wave P (tally js + tally w) (fun u =>
    C.map (js.map (readK u)) (w.map (readG u))) at h
  change Wave P (0 + tally w) (fun u => TaylorAt A o P [i,j] (w.map (readG u)))
  rw [TaylorAt_positive A o P [i,j] (by simp)]
  simpa only [hjs,zero_add,hk] using h

theorem printedCFTwoRowOperator31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) :
    Operator P (0 : Move J) (fun _ => component A o P [i,j]) := by
  intro w
  let C := Cubic.selected A o P
  have hbase := printedCFTwoTaylorOperator31 (J:=J) A o P i j w
  change Wave P (0 + tally w) (fun u => TaylorAt A o P [i,j] (w.map (readG u))) at hbase
  rw [zero_add,TaylorAt_positive A o P [i,j] (by simp)] at hbase
  have hread (u : Var J) : component A o P [i,j] (w.map (readG u)) =
      koszulSign k (twist (susp P) (w.map (readG u))) • C.map [i,j] (w.map (readG u)) := by
    exact congrFun (printedCFTwoRowComponent31 A o P i j) (w.map (readG u))
  have hsign (u : Var J) :
      koszulSign k (twist (susp P) (w.map (readG u))) =
        koszulSign k (twist (susp P) (w.map (readG (0 : Var J)))) :=
    (printedCFGroundTwistStable31 P w).sign u
  change Wave P (0 + tally w) (fun u => component A o P [i,j] (w.map (readG u)))
  simp only [zero_add,hread,hsign]
  exact hbase.mul _

#print axioms printedCFTwoTaylorOperator31
#print axioms printedCFTwoRowOperator31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
