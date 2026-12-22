import HigherReconstruction.HHAngularCFApplication
import HigherReconstruction.HHAngularCFA5
import HigherReconstruction.HHAngularGraphBrace

/-! The actual suspended CF Taylor operator, at any fixed original
aerial list, has uniform polynomial motion in the original ground
positions.  Positive lists are the same selected Charts.regular table;
the empty aerial list is the original binary multiplication.  This is a
statement about coefficients, not the L∞ identities. -/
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


theorem printedCFActualTaylorAtGroundOperator31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) :
    Operator P (0 : Move J) (fun _ => TaylorAt A o P js) := by
  by_cases h : js = []
  · rw [h,TaylorAt_empty]
    exact Operator.binary P
  · let C := Cubic.selected A o P
    let q : Key I → Track J (Key I) := fun j => (j,0)
    let tr := js.map q
    have ht (ks : List (Key I)) : tally (ks.map q) = 0 := by
      induction ks with
      | nil => rfl
      | cons a ks ih =>
        simp only [List.map_cons,tally_cons,ih,q,zero_add]
    have hk (u : Var J) : tr.map (readK u) = js := by
      have hfix (j : Key I) : readK u (q j) = j := by
        cases j
        simp [readK,q]
      have hh : readK u ∘ q = id := funext hfix
      simp only [tr,List.map_map,hh,List.map_id]
    have ho : Operator P (tally tr) (fun u => C.map (tr.map (readK u))) := C.regular tr
    intro w
    have hw := ho w
    change Wave P (tally tr+tally w) (fun u =>
      C.map (tr.map (readK u)) (w.map (readG u))) at hw
    change Wave P (0+tally w) (fun u => TaylorAt A o P js (w.map (readG u)))
    rw [TaylorAt_positive A o P js h]
    have htr : tally tr = 0 := ht js
    simpa only [htr,zero_add,hk] using hw

#print axioms printedCFActualTaylorAtGroundOperator31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
