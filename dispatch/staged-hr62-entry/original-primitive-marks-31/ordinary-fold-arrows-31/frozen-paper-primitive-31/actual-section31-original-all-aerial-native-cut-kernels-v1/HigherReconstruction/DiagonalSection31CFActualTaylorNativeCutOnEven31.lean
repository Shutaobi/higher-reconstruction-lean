import HigherReconstruction.DiagonalSection31CFActualTaylorHalfOnEven31
import HigherReconstruction.OddRoofBasis

/-! The same actual two actual Taylor components, on one literal
ordered insertion cut. Their native odd cut on doubled inputs is the
doubling of the actual even cut, including its suspended prefix sign.
This is a per-cut vector comparison, not an inferred equality of
summands from equality of whole brackets. -/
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




open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor

theorem printedCFActualTaylorNativeCutOnEven31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (l m r : List (E P)) :
    koszulSign k (Grid.index ks * degree (wt true P.g) (twiceInput l)) •
      Finsupp.linearCombination k
        (fun z => printedCFActualTaylorHalf31 A o P js (twiceInput l ++ z::twiceInput r))
        (printedCFActualTaylorHalf31 A o P ks (twiceInput m)) =
    HigherReconstruction.Characteristic.Unfold.double
      (koszulSign k (Grid.index ks * degree (wt false P.g) l) •
        Finsupp.linearCombination k
          (fun z => TaylorAt A o P js (l ++ z::r)) (TaylorAt A o P ks m)) := by
  let f : E P → L P := fun z => TaylorAt A o P js (l ++ z::r)
  let g : E P → L P := fun z =>
    printedCFActualTaylorHalf31 A o P js (twiceInput l ++ z::twiceInput r)
  have hread (z : E P) :
      g (twice z) = HigherReconstruction.Characteristic.Unfold.double (f z) := by
    have h := printedCFActualTaylorHalfOnEven31 A o P js (l ++ z::r)
    simpa only [f,g,twiceInput,twice,List.map_append,List.map_cons] using h
  have hc : (Finsupp.linearCombination k g).comp HigherReconstruction.Characteristic.Unfold.double =
      (HigherReconstruction.Characteristic.Unfold.double (k:=k) (B:=P.S)).comp
        (Finsupp.linearCombination k f) := by
    apply Finsupp.lhom_ext
    intro z q
    simp only [LinearMap.comp_apply,double_single,Finsupp.linearCombination_single,map_smul]
    exact congrArg (fun x : L P => q • x) (hread z)
  have hd : degree (wt true P.g) (twiceInput l) = degree (wt false P.g) l := by
    change degree (wt true P.g) (l.map twice) = degree (wt false P.g) l
    simp only [degree,List.map_map,Function.comp_def,doubled_degree]
  rw [hd,printedCFActualTaylorHalfOnEven31 A o P ks m,map_smul]
  exact congrArg (fun x : L P => koszulSign k (Grid.index ks * degree (wt false P.g) l) • x)
    (LinearMap.congr_fun hc (TaylorAt A o P ks m))

#print axioms printedCFActualTaylorNativeCutOnEven31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
