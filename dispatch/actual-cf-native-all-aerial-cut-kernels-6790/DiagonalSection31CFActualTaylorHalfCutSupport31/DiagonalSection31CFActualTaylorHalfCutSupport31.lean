import HigherReconstruction.DiagonalSection31CFActualTaylorHalfAt31
import HigherReconstruction.DiagonalSection31CFFirstHalfColumnSingle31

/-! The genuine inner half-column of the actual actual CF Taylor is
used in its outer native linearCombination on one ordered cut. We sum
over its exact finite polynomial support, including the slots whose
evaluation happens to vanish. No Fintype of exterior outputs is used. -/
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




theorem printedCFActualTaylorHalfCutSupportAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js ks : List (Key I)) (l m r : List (E P)) (v : E P) :
    koszulSign k (Grid.index ks * degree (wt true P.g) l) *
      (Finsupp.linearCombination k (fun z => printedCFActualTaylorHalf31 A o P js (l ++ z::r))
        (printedCFActualTaylorHalf31 A o P ks m)) v =
    ∑ y ∈ (printedCFActualTaylorColumn31 A o P ks (fun i => (m.get i).1)).support,
      let z : E P := (y.1,2*y.2+charge true m)
      koszulSign k (Grid.index ks * degree (wt true P.g) l) *
        (printedCFActualTaylorHalf31 A o P ks m z *
          printedCFActualTaylorHalf31 A o P js (l ++ z::r) v) := by
  let F := printedCFActualTaylorColumn31 A o P ks (fun i => (m.get i).1)
  let H := printedCFFirstHalfColumn31 P m.get
  let L := Finsupp.linearCombination k (fun z => printedCFActualTaylorHalf31 A o P js (l ++ z::r))
  let s := koszulSign k (Grid.index ks * degree (wt true P.g) l)
  change s * (L (H F)) v = _
  have hlin : (L (H F)) v =
      ∑ y ∈ F.support, (L (H (Finsupp.single y (F y)))) v := by
    conv_lhs => rw [← Finsupp.sum_single F,map_finsuppSum,map_finsuppSum]
    simp only [Finsupp.sum,Finsupp.finset_sum_apply]
  rw [hlin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let z : E P := (y.1,2*y.2+charge true m)
  change s * (L (printedCFFirstHalfColumn31 P m.get (Finsupp.single y (F y)))) v =
    s * (printedCFActualTaylorHalf31 A o P ks m z * printedCFActualTaylorHalf31 A o P js (l ++ z::r) v)
  rw [printedCFFirstHalfColumnSingle31]
  simp only [L,Finsupp.linearCombination_single,Finsupp.smul_apply,smul_eq_mul,List.ofFn_get]
  have h : printedCFActualTaylorHalf31 A o P ks m z =
    koszulSign k (cross true P.g m) *
      MvPolynomial.eval (fun i : Fin m.length => ((m.get i).2:k)/2) (F y) :=
    printedCFActualTaylorHalf_at31 A o P ks m y
  rw [h]

#print axioms printedCFActualTaylorHalfCutSupportAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
